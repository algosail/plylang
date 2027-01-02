mod cache;
mod complete;
mod definition;
mod format;
mod hover;
mod references;
mod symbols;
mod unused;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, VecDeque};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::{
    CompletionOptions, HoverProviderCapability, OneOf, ServerCapabilities,
    TextDocumentSyncCapability, TextDocumentSyncKind,
};
use plylang::span::Span;
use plylang::{
    buffer_notes_editor_cached, utf16_position, EditorCache, OpenFault, OpenText, Related, StackAt,
};

const CHANGE_DEBOUNCE: Duration = Duration::from_millis(80);

use cache::{OpenBuffer, OpenBuffers, WorkspaceCache};
use complete::{complete_with, Completion, CompletionKind};
use definition::definition;
use format::{format_document, FormatOptions};
use hover::hover_with_sites;
use references::references_in_document;
use serde::Deserialize;
use symbols::document_symbols;

fn main() {
    if let Err(error) = serve_stdio() {
        eprintln!("plylang-ls: {error}");
        std::process::exit(1);
    }
}

fn serve_stdio() -> Result<(), String> {
    let (connection, io_threads) = Connection::stdio();
    serve(connection)?;
    io_threads.join().map_err(|error| error.to_string())
}

fn serve(connection: Connection) -> Result<(), String> {
    let capabilities = ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        references_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        document_formatting_provider: Some(OneOf::Left(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![
                ".".to_string(),
                "/".to_string(),
                ">".to_string(),
                "\"".to_string(),
                "(".to_string(),
                ",".to_string(),
            ]),
            ..CompletionOptions::default()
        }),
        ..ServerCapabilities::default()
    };
    let capabilities = serde_json::to_value(capabilities).map_err(|error| error.to_string())?;
    connection
        .initialize(capabilities)
        .map_err(|error| error.to_string())?;
    let mut docs: HashMap<String, Opened> = HashMap::new();
    let mut cache = WorkspaceCache::new();
    let mut editor_cache = EditorCache::new();
    let mut pending: VecDeque<Message> = VecDeque::new();
    let mut dirty: Vec<(String, Instant)> = Vec::new();
    loop {
        if pending.is_empty() {
            if let Some(idx) = next_ready_dirty(&dirty, Instant::now()) {
                let (uri, _) = dirty.remove(idx);
                drain_into(&connection, &mut pending);
                if !pending.is_empty() {
                    dirty.insert(0, (uri, Instant::now()));
                    continue;
                }
                if docs.contains_key(&uri) {
                    refresh_and_propagate(&connection, &mut docs, &mut editor_cache, &uri)?;
                }
                continue;
            }
            let msg = if let Some(wait) = next_dirty_wait(&dirty, Instant::now()) {
                match connection.receiver.recv_timeout(wait) {
                    Ok(msg) => msg,
                    Err(error) if error.is_timeout() => continue,
                    Err(_) => break,
                }
            } else {
                let Ok(msg) = connection.receiver.recv() else {
                    break;
                };
                msg
            };
            let is_shutdown = matches!(&msg, Message::Request(r) if r.method == "shutdown");
            pending.push_back(msg);
            if !is_shutdown {
                drain_into(&connection, &mut pending);
            }
        } else {
            let has_shutdown = pending
                .iter()
                .any(|m| matches!(m, Message::Request(r) if r.method == "shutdown"));
            if !has_shutdown {
                drain_into(&connection, &mut pending);
            }
        }
        let Some(message) = pending.pop_front() else {
            continue;
        };
        match message {
            Message::Request(request) => {
                if connection
                    .handle_shutdown(&request)
                    .map_err(|error| error.to_string())?
                {
                    return Ok(());
                }
                if request.method == "textDocument/completion" {
                    let response = completion_response(&docs, &mut cache, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                if request.method == "textDocument/hover" {
                    if let Some(uri) = request_document_uri(&request) {
                        if let Some(pos) = dirty.iter().position(|(u, _)| u == &uri) {
                            dirty.remove(pos);
                            if docs.contains_key(&uri) {
                                refresh_and_propagate(
                                    &connection,
                                    &mut docs,
                                    &mut editor_cache,
                                    &uri,
                                )?;
                            }
                        }
                    }
                    let response = hover_response(&docs, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                if request.method == "textDocument/definition" {
                    let response = definition_response(&docs, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                if request.method == "textDocument/formatting" {
                    let response = formatting_response(&docs, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                if request.method == "textDocument/documentSymbol" {
                    let response = document_symbol_response(&docs, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                if request.method == "textDocument/references" {
                    let response = references_response(&docs, &request);
                    connection
                        .sender
                        .send(response.into())
                        .map_err(|error| error.to_string())?;
                    continue;
                }
                let response = Response::new_err(
                    request.id,
                    ErrorCode::MethodNotFound as i32,
                    "method not found".to_string(),
                );
                connection
                    .sender
                    .send(response.into())
                    .map_err(|error| error.to_string())?;
            }
            Message::Notification(notification) => {
                if let Some(uri) = closed_uri(&notification) {
                    dirty.retain(|(u, _)| u != &uri);
                    let path = docs
                        .get(&uri)
                        .map(|opened| opened.canonical.clone())
                        .unwrap_or_else(|| canonical_path(&uri));
                    docs.remove(&uri);
                    let stale = importers_of(&docs, &path, &uri);
                    for other in stale {
                        refresh(&connection, &mut docs, &mut editor_cache, &other)?;
                    }
                    continue;
                }
                if let Some(uri) = saved_uri(&notification) {
                    if let Some((_, due)) = dirty.iter_mut().find(|(u, _)| u == &uri) {
                        *due = Instant::now();
                    }
                    continue;
                }
                if let Some((uri, text, version, immediate)) = document_text(&notification) {
                    match docs.get_mut(&uri) {
                        Some(opened) => {
                            opened.text = text;
                            opened.version = version;
                        }
                        None => {
                            let canonical = canonical_path(&uri);
                            docs.insert(uri.clone(), Opened::new(canonical, text, version));
                        }
                    }
                    let due = if immediate {
                        Instant::now()
                    } else {
                        Instant::now() + CHANGE_DEBOUNCE
                    };
                    if let Some((_, existing)) = dirty.iter_mut().find(|(u, _)| u == &uri) {
                        *existing = due;
                    } else {
                        dirty.push((uri, due));
                    }
                }
            }
            Message::Response(_) => {}
        }
    }
    Ok(())
}

fn next_ready_dirty(dirty: &[(String, Instant)], now: Instant) -> Option<usize> {
    dirty.iter().position(|(_, due)| *due <= now)
}

fn next_dirty_wait(dirty: &[(String, Instant)], now: Instant) -> Option<Duration> {
    dirty
        .iter()
        .map(|(_, due)| due.saturating_duration_since(now))
        .min()
}

fn saved_uri(notification: &Notification) -> Option<String> {
    if notification.method != "textDocument/didSave" {
        return None;
    }
    let params: DidClose = serde_json::from_value(notification.params.clone()).ok()?;
    Some(params.text_document.uri)
}

fn drain_into(connection: &Connection, pending: &mut VecDeque<Message>) {
    while let Ok(msg) = connection.receiver.try_recv() {
        let is_shutdown = matches!(&msg, Message::Request(r) if r.method == "shutdown");
        pending.push_back(msg);
        if is_shutdown {
            break;
        }
    }
}

fn request_document_uri(request: &Request) -> Option<String> {
    request
        .params
        .get("textDocument")
        .and_then(|td| td.get("uri"))
        .and_then(|u| u.as_str())
        .map(str::to_string)
}

fn refresh_and_propagate(
    connection: &Connection,
    docs: &mut HashMap<String, Opened>,
    editor_cache: &mut EditorCache,
    uri: &str,
) -> Result<(), String> {
    let before = docs.get(uri).and_then(|opened| opened.surface.clone());
    refresh(connection, docs, editor_cache, uri)?;
    let after = docs.get(uri).and_then(|opened| opened.surface.clone());
    if before != after {
        let path = docs
            .get(uri)
            .map(|opened| opened.canonical.clone())
            .unwrap_or_else(|| canonical_path(uri));
        let stale = importers_of(docs, &path, uri);
        for other in stale {
            refresh(connection, docs, editor_cache, &other)?;
        }
    }
    Ok(())
}

fn document_text(notification: &Notification) -> Option<(String, String, Option<i32>, bool)> {
    match notification.method.as_str() {
        "textDocument/didOpen" => {
            let params: DidOpen = serde_json::from_value(notification.params.clone()).ok()?;
            Some((
                params.text_document.uri,
                params.text_document.text,
                params.text_document.version,
                true,
            ))
        }
        "textDocument/didChange" => {
            let params: DidChange = serde_json::from_value(notification.params.clone()).ok()?;
            let text = params.content_changes.last()?.text.clone();
            Some((
                params.text_document.uri,
                text,
                params.text_document.version,
                false,
            ))
        }
        _ => None,
    }
}

fn hover_response(docs: &HashMap<String, Opened>, request: &Request) -> Response {
    let params: HoverRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(error) => {
            return Response::new_err(
                request.id.clone(),
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(request.id.clone(), serde_json::Value::Null);
    };
    let path = uri_path(&params.text_document.uri);
    let Some(found) = hover_with_sites(
        &opened.text,
        std::path::Path::new(&path),
        params.position.line,
        params.position.character,
        &opened.sites,
    ) else {
        return Response::new_ok(request.id.clone(), serde_json::Value::Null);
    };
    let (start_line, start_character) = utf16_position(&opened.text, found.span.start);
    let (end_line, end_character) = utf16_position(&opened.text, found.span.end);
    Response::new_ok(
        request.id.clone(),
        serde_json::json!({
            "contents": { "kind": "markdown", "value": found.contents },
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            }
        }),
    )
}

fn definition_response(docs: &HashMap<String, Opened>, request: &Request) -> Response {
    let params: HoverRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(error) => {
            return Response::new_err(
                request.id.clone(),
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(request.id.clone(), serde_json::Value::Null);
    };
    let text = &opened.text;
    let path = uri_path(&params.text_document.uri);
    let Some(found) = definition(
        text,
        std::path::Path::new(&path),
        params.position.line,
        params.position.character,
    ) else {
        return Response::new_ok(request.id.clone(), serde_json::Value::Null);
    };
    let (uri, target) = if found.path == std::path::Path::new(&path) {
        (params.text_document.uri.clone(), text.clone())
    } else {
        let canonical_target = std::fs::canonicalize(&found.path).unwrap_or_else(|_| found.path.clone());
        let open_match = docs
            .iter()
            .find(|(doc_uri, _)| canonical_path(doc_uri) == canonical_target)
            .map(|(doc_uri, doc)| (doc_uri.clone(), doc.text.clone()));
        if let Some(hit) = open_match {
            hit
        } else {
            let Ok(disk) = std::fs::read_to_string(&found.path) else {
                return Response::new_ok(request.id.clone(), serde_json::Value::Null);
            };
            let Ok(url) = url::Url::from_file_path(&found.path) else {
                return Response::new_ok(request.id.clone(), serde_json::Value::Null);
            };
            (url.to_string(), disk)
        }
    };
    let (start_line, start_character) = utf16_position(&target, found.span.start);
    let (end_line, end_character) = utf16_position(&target, found.span.end);
    Response::new_ok(
        request.id.clone(),
        serde_json::json!({
            "uri": uri,
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            }
        }),
    )
}

fn open_buffers(docs: &HashMap<String, Opened>) -> OpenBuffers<'_> {
    docs.values()
        .map(|opened| {
            (
                opened.canonical.clone(),
                OpenBuffer {
                    text: opened.text.as_str(),
                    checked: opened.checked.as_deref(),
                    version: opened.version,
                },
            )
        })
        .collect()
}

fn completion_response(
    docs: &HashMap<String, Opened>,
    cache: &mut WorkspaceCache,
    request: &Request,
) -> Response {
    let params: HoverRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(_) => {
            return Response::new_ok(
                request.id.clone(),
                serde_json::json!({ "isIncomplete": false, "items": [] }),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(
            request.id.clone(),
            serde_json::json!({ "isIncomplete": false, "items": [] }),
        );
    };
    let text = &opened.text;
    let path = uri_path(&params.text_document.uri);
    let open = open_buffers(docs);
    let reply = complete_with(
        text,
        std::path::Path::new(&path),
        params.position.line,
        params.position.character,
        Some(&opened.sites),
        cache,
        &open,
    );
    let mut range_cache: Option<(Span, (u32, u32, u32, u32))> = None;
    let items = reply
        .items
        .into_iter()
        .map(|item| {
            let range = match range_cache {
                Some((span, coords)) if span == item.replace => coords,
                _ => {
                    let (sl, sc) = utf16_position(text, item.replace.start);
                    let (el, ec) = utf16_position(text, item.replace.end);
                    let coords = (sl, sc, el, ec);
                    range_cache = Some((item.replace, coords));
                    coords
                }
            };
            completion_item(range, &item)
        })
        .collect::<Vec<_>>();
    Response::new_ok(
        request.id.clone(),
        serde_json::json!({ "isIncomplete": reply.is_incomplete, "items": items }),
    )
}

fn formatting_response(docs: &HashMap<String, Opened>, request: &Request) -> Response {
    let params: FormattingRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(error) => {
            return Response::new_err(
                request.id.clone(),
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(request.id.clone(), serde_json::json!([]));
    };
    let options = FormatOptions {
        tab_size: params.options.tab_size.unwrap_or(2) as usize,
        insert_spaces: params.options.insert_spaces.unwrap_or(true),
    };
    let Some(formatted) = format_document(&opened.text, options) else {
        return Response::new_ok(request.id.clone(), serde_json::json!([]));
    };
    if formatted == opened.text {
        return Response::new_ok(request.id.clone(), serde_json::json!([]));
    }
    let (end_line, end_char) = utf16_position(&opened.text, opened.text.len() as u32);
    Response::new_ok(
        request.id.clone(),
        serde_json::json!([{
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": end_line, "character": end_char },
            },
            "newText": formatted,
        }]),
    )
}

fn document_symbol_response(docs: &HashMap<String, Opened>, request: &Request) -> Response {
    let params: DocumentSymbolRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(error) => {
            return Response::new_err(
                request.id.clone(),
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(request.id.clone(), serde_json::json!([]));
    };
    let path = uri_path(&params.text_document.uri);
    let syms = document_symbols(&opened.text, Path::new(&path));
    Response::new_ok(request.id.clone(), serde_json::Value::Array(syms))
}

fn references_response(docs: &HashMap<String, Opened>, request: &Request) -> Response {
    let params: ReferencesRequest = match serde_json::from_value(request.params.clone()) {
        Ok(params) => params,
        Err(error) => {
            return Response::new_err(
                request.id.clone(),
                ErrorCode::InvalidParams as i32,
                error.to_string(),
            );
        }
    };
    let Some(opened) = docs.get(&params.text_document.uri) else {
        return Response::new_ok(request.id.clone(), serde_json::json!([]));
    };
    let path = uri_path(&params.text_document.uri);
    let spans = references_in_document(
        &opened.text,
        Path::new(&path),
        params.position.line,
        params.position.character,
        params.context.include_declaration,
    );
    let locations: Vec<serde_json::Value> = spans
        .into_iter()
        .map(|span| {
            let (sl, sc) = utf16_position(&opened.text, span.start);
            let (el, ec) = utf16_position(&opened.text, span.end);
            serde_json::json!({
                "uri": params.text_document.uri,
                "range": {
                    "start": { "line": sl, "character": sc },
                    "end": { "line": el, "character": ec },
                }
            })
        })
        .collect();
    Response::new_ok(request.id.clone(), serde_json::Value::Array(locations))
}

fn completion_item(range: (u32, u32, u32, u32), item: &Completion) -> serde_json::Value {
    let (start_line, start_character, end_line, end_character) = range;
    let filter_text = if item.insert.starts_with('.') {
        &item.insert
    } else {
        &item.label
    };
    let mut value = serde_json::json!({
        "label": item.label,
        "kind": kind_code(item.kind),
        "filterText": filter_text,
        "sortText": item.sort,
        "textEdit": {
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            },
            "newText": item.insert,
        }
    });
    if !item.detail.is_empty() {
        value["detail"] = serde_json::json!(item.detail);
    }
    if !item.documentation.is_empty() {
        value["documentation"] = serde_json::json!({
            "kind": "markdown",
            "value": item.documentation,
        });
    }
    value
}

fn kind_code(kind: CompletionKind) -> u32 {
    match kind {
        CompletionKind::Keyword => 14,
        CompletionKind::Word => 3,
        CompletionKind::Constructor => 4,
        CompletionKind::Type => 22,
        CompletionKind::TypeVar => 25,
        CompletionKind::Module => 9,
        CompletionKind::Field => 5,
        CompletionKind::Class => 7,
    }
}

fn closed_uri(notification: &Notification) -> Option<String> {
    if notification.method != "textDocument/didClose" {
        return None;
    }
    let params: DidClose = serde_json::from_value(notification.params.clone()).ok()?;
    Some(params.text_document.uri)
}

fn publish(
    uri: &str,
    text: &str,
    notes: &plylang::BufferNotes,
    docs: &HashMap<String, Opened>,
) -> Notification {
    let mut diagnostics = Vec::new();
    for error in &notes.errors {
        let (start_line, start_character) = utf16_position(text, error.span.start);
        let (end_line, end_character) = utf16_position(text, error.span.end);
        let mut value = serde_json::json!({
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            },
            "severity": 1,
            "source": "plylang",
            "code": error.code,
            "codeDescription": { "href": error.url() },
            "message": error.reported(),
        });
        attach_related(&mut value, docs, error.related.as_ref());
        diagnostics.push(value);
    }
    for hint in &notes.hints {
        let (start_line, start_character) = utf16_position(text, hint.span.start);
        let (end_line, end_character) = utf16_position(text, hint.span.end);
        let mut value = serde_json::json!({
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            },
            "severity": 4,
            "source": "plylang",
            "message": hint.message,
        });
        if hint.unnecessary {
            value["tags"] = serde_json::json!([1]);
        }
        attach_related(&mut value, docs, hint.related.as_ref());
        diagnostics.push(value);
    }
    let mut params = serde_json::json!({
        "uri": uri,
        "diagnostics": diagnostics,
    });
    if let Some(version) = docs.get(uri).and_then(|opened| opened.version) {
        params["version"] = serde_json::json!(version);
    }
    Notification {
        method: "textDocument/publishDiagnostics".to_string(),
        params,
    }
}

fn attach_related(
    value: &mut serde_json::Value,
    docs: &HashMap<String, Opened>,
    related: Option<&Related>,
) {
    let Some(related) = related else {
        return;
    };
    value["relatedInformation"] = serde_json::json!([related_information(docs, related)]);
}

fn related_information(docs: &HashMap<String, Opened>, related: &Related) -> serde_json::Value {
    let path = PathBuf::from(&related.path);
    let canonical = std::fs::canonicalize(&path).unwrap_or(path);
    let text = docs
        .iter()
        .find_map(|(uri, opened)| (canonical_path(uri) == canonical).then(|| opened.text.clone()))
        .or_else(|| std::fs::read_to_string(&canonical).ok())
        .unwrap_or_default();
    let (start_line, start_character) = utf16_position(&text, related.span.start);
    let (end_line, end_character) = utf16_position(&text, related.span.end);
    let uri = url::Url::from_file_path(&canonical)
        .map(|url| url.to_string())
        .unwrap_or_else(|_| related.path.clone());
    serde_json::json!({
        "location": {
            "uri": uri,
            "range": {
                "start": { "line": start_line, "character": start_character },
                "end": { "line": end_line, "character": end_character },
            }
        },
        "message": related.message,
    })
}

/// Publish this buffer. Callers recheck an importer when this file's surface
/// changes, including the step from a surface to none and back.
fn refresh(
    connection: &Connection,
    docs: &mut HashMap<String, Opened>,
    editor_cache: &mut EditorCache,
    uri: &str,
) -> Result<(), String> {
    let notes = notes_of(docs, editor_cache, uri);
    let notification = {
        let text = &docs[uri].text;
        publish(uri, text, &notes, docs)
    };
    if let Some(opened) = docs.get_mut(uri) {
        if !notes.sites.is_empty() || notes.errors.is_empty() {
            opened.sites = notes.sites;
        }
        opened.deps = notes.deps;
        if let Some(surface) = notes.surface {
            opened.checked = Some(opened.text.clone());
            opened.surface = Some(surface);
            opened.fault = None;
        } else {
            opened.surface = None;
            opened.fault = notes.error.map(|error| OpenFault {
                span: error.span,
                message: error.message,
            });
        }
    }
    connection
        .sender
        .send(notification.into())
        .map_err(|error| error.to_string())
}

fn notes_of(
    docs: &HashMap<String, Opened>,
    editor_cache: &mut EditorCache,
    uri: &str,
) -> plylang::BufferNotes {
    let path = uri_path(uri);
    let mut held = Vec::new();
    for (other, opened) in docs {
        let broken = opened.surface.is_none();
        held.push((
            uri_path(other),
            opened.text.as_str(),
            if broken {
                opened.checked.as_deref()
            } else {
                None
            },
            if broken { opened.fault.as_ref() } else { None },
        ));
    }
    let open: Vec<OpenText<'_>> = held
        .iter()
        .map(|(file, text, checked, fault)| OpenText {
            path: Path::new(file.as_str()),
            text,
            checked: *checked,
            fault: *fault,
        })
        .collect();
    buffer_notes_editor_cached(
        editor_cache,
        Path::new(&path),
        &docs[uri].text,
        &open,
        unused::unused_imports,
    )
}

fn importers_of(docs: &HashMap<String, Opened>, path: &Path, skip: &str) -> Vec<String> {
    let mut found = Vec::new();
    for (uri, opened) in docs {
        if uri == skip {
            continue;
        }
        if opened.deps.iter().any(|dep| dep == path) {
            found.push(uri.clone());
        }
    }
    found
}

fn canonical_path(uri: &str) -> PathBuf {
    let path = PathBuf::from(uri_path(uri));
    std::fs::canonicalize(&path).unwrap_or(path)
}

fn uri_path(uri: &str) -> String {
    if let Ok(parsed) = url::Url::parse(uri) {
        if let Ok(path) = parsed.to_file_path() {
            return path.to_string_lossy().into_owned();
        }
    }
    let raw = uri.strip_prefix("file://").unwrap_or(uri);
    let mut bytes = Vec::new();
    let chars = raw.as_bytes();
    let mut index = 0;
    while index < chars.len() {
        if chars[index] == b'%' && index + 2 < chars.len() {
            let hex = std::str::from_utf8(&chars[index + 1..index + 3]).unwrap_or("");
            if let Ok(byte) = u8::from_str_radix(hex, 16) {
                bytes.push(byte);
                index += 3;
                continue;
            }
        }
        bytes.push(chars[index]);
        index += 1;
    }
    String::from_utf8(bytes).unwrap_or_else(|_| raw.to_string())
}

struct Opened {
    canonical: PathBuf,
    text: String,
    version: Option<i32>,
    sites: Vec<StackAt>,
    /// Canonical paths loaded by the last check of this buffer.
    deps: Vec<PathBuf>,
    /// Last text whose check produced a surface.
    checked: Option<String>,
    /// Fingerprint of that surface. `None` while the file does not check.
    surface: Option<String>,
    /// The error in `text` while `surface` is `None`.
    fault: Option<OpenFault>,
}

impl Opened {
    fn new(canonical: PathBuf, text: String, version: Option<i32>) -> Self {
        Self {
            canonical,
            text,
            version,
            sites: Vec::new(),
            deps: Vec::new(),
            checked: None,
            surface: None,
            fault: None,
        }
    }
}

#[derive(Deserialize)]
struct DidClose {
    #[serde(rename = "textDocument")]
    text_document: HoverDocument,
}

#[derive(Deserialize)]
struct DidOpen {
    #[serde(rename = "textDocument")]
    text_document: OpenDocument,
}

#[derive(Deserialize)]
struct OpenDocument {
    uri: String,
    text: String,
    #[serde(default)]
    version: Option<i32>,
}

#[derive(Deserialize)]
struct DidChange {
    #[serde(rename = "textDocument")]
    text_document: ChangeDocument,
    #[serde(rename = "contentChanges")]
    content_changes: Vec<Change>,
}

#[derive(Deserialize)]
struct ChangeDocument {
    uri: String,
    #[serde(default)]
    version: Option<i32>,
}

#[derive(Deserialize)]
struct Change {
    text: String,
}

#[derive(Deserialize)]
struct HoverRequest {
    #[serde(rename = "textDocument")]
    text_document: HoverDocument,
    position: Position,
}

#[derive(Deserialize)]
struct DocumentSymbolRequest {
    #[serde(rename = "textDocument")]
    text_document: HoverDocument,
}

#[derive(Deserialize)]
struct FormattingRequest {
    #[serde(rename = "textDocument")]
    text_document: HoverDocument,
    #[serde(default)]
    options: FormattingOptionsParam,
}

#[derive(Deserialize, Default)]
struct FormattingOptionsParam {
    #[serde(rename = "tabSize")]
    tab_size: Option<u32>,
    #[serde(rename = "insertSpaces")]
    insert_spaces: Option<bool>,
}

#[derive(Deserialize)]
struct ReferencesRequest {
    #[serde(rename = "textDocument")]
    text_document: HoverDocument,
    position: Position,
    #[serde(default)]
    context: ReferenceContext,
}

#[derive(Deserialize, Default)]
struct ReferenceContext {
    #[serde(rename = "includeDeclaration", default = "default_true")]
    include_declaration: bool,
}

fn default_true() -> bool {
    true
}

#[derive(Deserialize)]
struct HoverDocument {
    uri: String,
}

#[derive(Deserialize)]
struct Position {
    line: u32,
    character: u32,
}

