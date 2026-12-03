use std::thread;
use std::time::Duration;

use lsp_server::{Connection, Message, Notification, Request, RequestId};
use serde_json::json;

use super::serve;

#[test]
fn publishes_the_parse_diagnostic() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    assert!(matches!(initialize, Message::Response(_)));
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": f ( Int -- Int )\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");
    let message = notification.params["diagnostics"][0]["message"]
        .as_str()
        .unwrap();
    assert_eq!(
        message,
        "PL0030: missing body\nhttps://github.com/algosail/plylang/blob/main/docs/Errors.md#pl0030"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn publishes_the_type_diagnostic() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    assert!(matches!(initialize, Message::Response(_)));
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": f ( Str -- Int )\n  dup drop\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");
    let message = notification.params["diagnostics"][0]["message"]
        .as_str()
        .unwrap();
    assert_eq!(
        message,
        "PL0061: type mismatch: expected Int, found Str\nhttps://github.com/algosail/plylang/blob/main/docs/Errors.md#pl0061"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn hovers_the_stack_scheme() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    assert!(matches!(initialize, Message::Response(_)));
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": double ( Int -- Int )\n  dup drop\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");
    assert!(notification.params["diagnostics"]
        .as_array()
        .unwrap()
        .is_empty());

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/hover".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": 1, "character": 2 },
            }),
        }))
        .unwrap();
    let hovered = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("hover");
    let Message::Response(response) = hovered else {
        panic!("expected hover, got {hovered:?}");
    };
    let contents = response.result.unwrap()["contents"].clone();
    assert_eq!(contents["kind"].as_str().unwrap(), "markdown");
    assert_eq!(
        contents["value"].as_str().unwrap(),
        "```ply\n: dup ( ..s a -- ..s a a )\n```\n\nCopies the top value. On `x y` the result is `x y y`.\n\n```ply\nInt\nInt Int\n```"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/hover".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": 0, "character": 4 },
            }),
        }))
        .unwrap();
    let hovered = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("hover def");
    let Message::Response(response) = hovered else {
        panic!("expected hover, got {hovered:?}");
    };
    assert_eq!(
        response.result.unwrap()["contents"]["value"]
            .as_str()
            .unwrap(),
        "```ply\n: double ( Int -- Int )\n```"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(4),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn completes_a_word() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    assert!(matches!(initialize, Message::Response(_)));
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": double ( Int -- Int )\n  du\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/completion".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": 1, "character": 4 },
            }),
        }))
        .unwrap();
    let completed = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("completion");
    let Message::Response(response) = completed else {
        panic!("expected completion, got {completed:?}");
    };
    let items = response.result.unwrap()["items"]
        .as_array()
        .unwrap()
        .clone();
    let dup = items.iter().find(|item| item["label"] == "dup").unwrap();
    assert_eq!(dup["kind"], 3);
    assert_eq!(dup["detail"], "..s a -- ..s a a");
    assert_eq!(dup["textEdit"]["newText"], "dup");
    assert!(items.iter().any(|item| item["label"] == "double"));

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn completes_a_record_field() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    let Message::Response(response) = initialize else {
        panic!("expected initialize, got {initialize:?}");
    };
    let triggers = response.result.unwrap()["capabilities"]["completionProvider"]
        ["triggerCharacters"]
        .as_array()
        .unwrap()
        .clone();
    assert!(triggers.iter().any(|item| item == "="));
    assert!(triggers.iter().any(|item| item == ":"));
    assert!(triggers.iter().any(|item| item == "#"));
    assert!(triggers.iter().any(|item| item == "@"));

    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source =
        "; Person = Person name : Str, age : Int\n\n: get ( Person -- Person )\n  1 >>\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/completion".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": 3, "character": 6 },
            }),
        }))
        .unwrap();
    let completed = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("completion");
    let Message::Response(response) = completed else {
        panic!("expected completion, got {completed:?}");
    };
    let items = response.result.unwrap()["items"]
        .as_array()
        .unwrap()
        .clone();
    assert_eq!(
        items
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect::<Vec<_>>(),
        vec!["age", "name"]
    );
    let name = items.iter().find(|item| item["label"] == "name").unwrap();
    assert_eq!(name["kind"], 5);
    assert_eq!(name["detail"], "Str");
    assert_eq!(name["textEdit"]["newText"], "name");
    assert_eq!(name["textEdit"]["range"]["start"]["character"], 6);
    assert_eq!(name["textEdit"]["range"]["end"]["character"], 6);

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn jumps_to_the_definition() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({
                "processId": null,
                "capabilities": {},
            }),
        }))
        .unwrap();
    let initialize = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    let Message::Response(response) = initialize else {
        panic!("expected initialize, got {initialize:?}");
    };
    assert_eq!(
        response.result.unwrap()["capabilities"]["definitionProvider"],
        json!(true)
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": double ( Int -- Int )\n  dup double\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/M.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    assert_eq!(notification.method, "textDocument/publishDiagnostics");

    let use_at = source.rfind("double").unwrap();
    let (line, character) = position(source, use_at);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/definition".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let defined = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("definition");
    let Message::Response(response) = defined else {
        panic!("expected definition, got {defined:?}");
    };
    let result = response.result.unwrap();
    assert_eq!(result["uri"], "file:///tmp/M.ply");
    let decl = source.find("double").unwrap();
    let (start_line, start_character) = position(source, decl);
    let (end_line, end_character) = position(source, decl + "double".len());
    assert_eq!(result["range"]["start"]["line"], start_line);
    assert_eq!(result["range"]["start"]["character"], start_character);
    assert_eq!(result["range"]["end"]["line"], end_line);
    assert_eq!(result["range"]["end"]["character"], end_character);

    let dup_at = source.find("dup").unwrap();
    let (line, character) = position(source, dup_at);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/definition".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let defined = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("builtin");
    let Message::Response(response) = defined else {
        panic!("expected definition, got {defined:?}");
    };
    assert!(response.result.unwrap().is_null());

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(4),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

fn position(source: &str, offset: usize) -> (u32, u32) {
    let line = source[..offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count() as u32;
    let line_start = source[..offset]
        .rfind('\n')
        .map(|index| index + 1)
        .unwrap_or(0);
    let character = source[line_start..offset].encode_utf16().count() as u32;
    (line, character)
}

#[test]
fn republishes_an_importer_when_an_export_disappears() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root =
        std::env::temp_dir().join(format!("plylang-ls-export-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(root.join("src/Data")).unwrap();
    std::fs::write(
        root.join("package.json"),
        "{\n  \"ply\": { \"language\": 1, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let lib = "@ kept\n\n: kept ( Int -- Int )\n  dup drop\n";
    let hidden = "@\n\n: kept ( Int -- Int )\n  dup drop\n";
    let app = "@ go\n~ \"Data/Lib\" kept\n\n: go ( Int -- Int )\n  kept\n";
    let other = "@ id\n\n: id ( Int -- Int )\n  dup drop\n";
    std::fs::write(root.join("src/Data/Lib.ply"), lib).unwrap();
    std::fs::write(root.join("src/App.ply"), app).unwrap();
    std::fs::write(root.join("src/Other.ply"), other).unwrap();
    let lib_uri = url::Url::from_file_path(root.join("src/Data/Lib.ply"))
        .unwrap()
        .to_string();
    let app_uri = url::Url::from_file_path(root.join("src/App.ply"))
        .unwrap()
        .to_string();
    let other_uri = url::Url::from_file_path(root.join("src/Other.ply"))
        .unwrap()
        .to_string();

    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "processId": null, "capabilities": {} }),
        }))
        .unwrap();
    client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();

    for (uri, text) in [(&lib_uri, lib), (&app_uri, app), (&other_uri, other)] {
        client
            .sender
            .send(Message::Notification(Notification {
                method: "textDocument/didOpen".to_string(),
                params: json!({
                    "textDocument": {
                        "uri": uri,
                        "languageId": "ply",
                        "version": 1,
                        "text": text,
                    }
                }),
            }))
            .unwrap();
        let opened = drain_diagnostics(&client);
        assert_eq!(opened.len(), 1, "{opened:?}");
        assert_eq!(opened[0]["uri"], *uri);
        assert!(
            opened[0]["diagnostics"].as_array().unwrap().is_empty(),
            "{opened:?}"
        );
    }

    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": lib_uri },
                "contentChanges": [{ "text": hidden }],
            }),
        }))
        .unwrap();
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 2, "{published:?}");
    assert_eq!(published[0]["uri"], lib_uri);
    assert!(
        published[0]["diagnostics"].as_array().unwrap().is_empty(),
        "{published:?}"
    );
    assert_eq!(published[1]["uri"], app_uri);
    let message = published[1]["diagnostics"][0]["message"].as_str().unwrap();
    assert!(message.starts_with("PL0091:"), "{message}");
    assert!(message.contains("does not export kept"), "{message}");
    assert!(!published.iter().any(|item| item["uri"] == other_uri));

    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": lib_uri },
                "contentChanges": [{ "text": lib }],
            }),
        }))
        .unwrap();
    let cleared = drain_diagnostics(&client);
    assert_eq!(cleared.len(), 2, "{cleared:?}");
    assert_eq!(cleared[0]["uri"], lib_uri);
    assert_eq!(cleared[1]["uri"], app_uri);
    assert!(
        cleared[1]["diagnostics"].as_array().unwrap().is_empty(),
        "{cleared:?}"
    );

    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": lib_uri },
                "contentChanges": [{ "text": hidden }],
            }),
        }))
        .unwrap();
    let hidden_again = drain_diagnostics(&client);
    assert_eq!(hidden_again.len(), 2, "{hidden_again:?}");
    assert!(
        hidden_again[1]["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .starts_with("PL0091:"),
        "{hidden_again:?}"
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didClose".to_string(),
            params: json!({ "textDocument": { "uri": lib_uri } }),
        }))
        .unwrap();
    let closed = drain_diagnostics(&client);
    assert_eq!(closed.len(), 1, "{closed:?}");
    assert_eq!(closed[0]["uri"], app_uri);
    assert!(
        closed[0]["diagnostics"].as_array().unwrap().is_empty(),
        "{closed:?}"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn publishes_every_word_error_and_hovers_the_next_word() {
    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "processId": null, "capabilities": {} }),
        }))
        .unwrap();
    client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source = ": broken ( Int -- Int )\n  dup\n: later ( Int -- Int )\n  dup drop\n: also ( Int -- Int )\n  swap\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/Words.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let published = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("diagnostics");
    let Message::Notification(notification) = published else {
        panic!("expected diagnostics, got {published:?}");
    };
    let diagnostics = notification.params["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert!(
        diagnostics[0]["message"]
            .as_str()
            .unwrap()
            .contains("type mismatch"),
        "{diagnostics:?}"
    );
    assert!(
        diagnostics[1]["message"]
            .as_str()
            .unwrap()
            .contains("stack underflow"),
        "{diagnostics:?}"
    );

    let drop_at = source.rfind("drop").unwrap();
    let (line, character) = position(source, drop_at);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/hover".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Words.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let hovered = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("hover");
    let Message::Response(response) = hovered else {
        panic!("expected hover, got {hovered:?}");
    };
    let contents = response.result.unwrap()["contents"]["value"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(contents.contains("Int Int\nInt"), "{contents}");

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
}

#[test]
fn fades_an_unused_import() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root =
        std::env::temp_dir().join(format!("plylang-ls-unused-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::write(
        root.join("package.json"),
        "{\n  \"ply\": { \"language\": 1, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let host = "@ spare, kept\n\n: spare ( -- Num )\n  1\n\n: kept ( -- Num )\n  1\n";
    let app = "@ go\n~ \"Host\" spare, kept\n\n: go ( -- Num )\n  kept\n";
    std::fs::write(root.join("src/Host.ply"), host).unwrap();
    std::fs::write(root.join("src/App.ply"), app).unwrap();
    let app_uri = url::Url::from_file_path(root.join("src/App.ply"))
        .unwrap()
        .to_string();

    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "processId": null, "capabilities": {} }),
        }))
        .unwrap();
    client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": app_uri,
                    "languageId": "ply",
                    "version": 1,
                    "text": app,
                }
            }),
        }))
        .unwrap();
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 1, "{published:?}");
    let diagnostics = published[0]["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0]["severity"], 4);
    assert_eq!(diagnostics[0]["tags"], json!([1]));
    assert_eq!(diagnostics[0]["message"], "unused word spare");
    assert_eq!(diagnostics[0]["range"]["start"]["line"], 1);
    let column = app.lines().nth(1).unwrap().find("spare").unwrap() as u64;
    let start = diagnostics[0]["range"]["start"]["character"]
        .as_u64()
        .unwrap();
    let end = diagnostics[0]["range"]["end"]["character"]
        .as_u64()
        .unwrap();
    assert_eq!((start, end), (column, column + 5));

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
    let _ = std::fs::remove_dir_all(root);
}

#[test]
fn a_body_edit_does_not_republish_importers() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root =
        std::env::temp_dir().join(format!("plylang-ls-surface-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(root.join("src/Data")).unwrap();
    std::fs::write(
        root.join("package.json"),
        "{\n  \"ply\": { \"language\": 1, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let good = "@ answer\n\n: answer ( -- Num )\n  1\n";
    let body = "@ answer\n\n: answer ( -- Num )\n  2\n";
    let scheme = "@ answer\n\n: answer ( -- Str )\n  \"a\"\n";
    let hidden = "@\n\n: answer ( -- Num )\n  1\n";
    let broken = "@ answer\n\n:::\n";
    let broken_more = "@ answer\n\n::::\n";
    let app = "@ go\n~ \"Data/Lib\" answer\n\n: go ( -- Num )\n  answer\n";
    std::fs::write(root.join("src/Data/Lib.ply"), good).unwrap();
    std::fs::write(root.join("src/App.ply"), app).unwrap();
    let lib_uri = url::Url::from_file_path(root.join("src/Data/Lib.ply"))
        .unwrap()
        .to_string();
    let app_uri = url::Url::from_file_path(root.join("src/App.ply"))
        .unwrap()
        .to_string();

    let (server, client) = Connection::memory();
    let server = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "processId": null, "capabilities": {} }),
        }))
        .unwrap();
    client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response");
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    for (uri, text) in [(&lib_uri, good), (&app_uri, app)] {
        client
            .sender
            .send(Message::Notification(Notification {
                method: "textDocument/didOpen".to_string(),
                params: json!({
                    "textDocument": {
                        "uri": uri,
                        "languageId": "ply",
                        "version": 1,
                        "text": text,
                    }
                }),
            }))
            .unwrap();
        let opened = drain_diagnostics(&client);
        assert_eq!(opened.len(), 1, "{opened:?}");
        assert_eq!(opened[0]["uri"], *uri);
        assert!(
            opened[0]["diagnostics"].as_array().unwrap().is_empty(),
            "{opened:?}"
        );
    }

    let change = |text: &str| {
        client
            .sender
            .send(Message::Notification(Notification {
                method: "textDocument/didChange".to_string(),
                params: json!({
                    "textDocument": { "uri": lib_uri },
                    "contentChanges": [{ "text": text }],
                }),
            }))
            .unwrap();
    };

    change(body);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 1, "{published:?}");
    assert_eq!(published[0]["uri"], lib_uri);

    change(scheme);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 2, "{published:?}");
    assert_eq!(published[0]["uri"], lib_uri);
    assert_eq!(published[1]["uri"], app_uri);
    let message = published[1]["diagnostics"][0]["message"].as_str().unwrap();
    assert!(message.contains("type mismatch"), "{message}");

    change(hidden);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 2, "{published:?}");
    assert_eq!(published[1]["uri"], app_uri);
    let diagnostic = &published[1]["diagnostics"][0];
    let message = diagnostic["message"].as_str().unwrap();
    assert!(message.starts_with("PL0091:"), "{message}");
    assert!(message.contains("does not export answer"), "{message}");
    let related = &diagnostic["relatedInformation"][0];
    assert!(
        related["location"]["uri"]
            .as_str()
            .unwrap()
            .contains("Lib.ply"),
        "{related}"
    );
    assert_eq!(related["message"], "does not export answer");
    assert_eq!(related["location"]["range"]["start"]["line"], 0);
    assert_eq!(related["location"]["range"]["start"]["character"], 0);

    change(broken);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 2, "{published:?}");
    let diagnostics = published[1]["diagnostics"].as_array().unwrap();
    let hint = diagnostics
        .iter()
        .find(|item| item["message"].as_str().unwrap().contains("does not check"))
        .expect("stale hint");
    assert_eq!(hint["severity"], 4);
    assert!(hint.get("tags").is_none(), "{hint}");
    assert_eq!(hint["message"], "Data/Lib does not check");
    let jump = &hint["relatedInformation"][0];
    assert!(
        jump["location"]["uri"]
            .as_str()
            .unwrap()
            .contains("Lib.ply"),
        "{jump}"
    );
    assert!(!jump["message"].as_str().unwrap().is_empty());

    change(broken_more);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 1, "{published:?}");
    assert_eq!(published[0]["uri"], lib_uri);

    change(good);
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 2, "{published:?}");
    assert_eq!(published[1]["uri"], app_uri);
    assert!(
        published[1]["diagnostics"].as_array().unwrap().is_empty(),
        "{published:?}"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    server.join().unwrap().unwrap();
    let _ = std::fs::remove_dir_all(root);
}

fn drain_diagnostics(client: &Connection) -> Vec<serde_json::Value> {
    let mut out = Vec::new();
    let mut wait = Duration::from_secs(2);
    while let Ok(message) = client.receiver.recv_timeout(wait) {
        let Message::Notification(notification) = message else {
            panic!("expected diagnostics, got {message:?}");
        };
        assert_eq!(notification.method, "textDocument/publishDiagnostics");
        out.push(notification.params);
        wait = Duration::from_millis(200);
    }
    out
}
