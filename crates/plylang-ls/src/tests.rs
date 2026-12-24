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
    let source = ".run [ dup\n";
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
        "PL0051: unterminated quotation\nhttps://github.com/algosail/plylang/blob/main/docs/Errors.md#pl0051"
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
    let source = ".def f ( Str -- Int )\n  dup drop\n;\n";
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
        "PL0061: type mismatch: expected Int, found Str\n  stack at end of word: Str, expected: Int\nhttps://github.com/algosail/plylang/blob/main/docs/Errors.md#pl0061"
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
    let source = ".def double ( Int -- Int )\n  dup drop\n;\n";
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
        "```ply\n.def dup ( ..s a -- ..s a a ) ;\n```\n\nCopies the top value. On `x y` the result is `x y y`.\n\n```ply\nInt\nInt Int\n```"
    );

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/hover".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/M.ply" },
                "position": { "line": 0, "character": 6 },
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
        "```ply\n.def double ( Int -- Int ) ;\n```"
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
    let source = ".def double ( Int -- Int )\n  du\n;\n";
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
    assert!(triggers.iter().any(|item| item == ">"));
    assert!(triggers.iter().any(|item| item == "."));
    assert!(triggers.iter().any(|item| item == "/"));
    assert!(triggers.iter().any(|item| item == "\""));
    assert!(!triggers.iter().any(|item| item == ":"));
    assert!(!triggers.iter().any(|item| item == "#"));
    assert!(!triggers.iter().any(|item| item == "@"));
    assert!(!triggers.iter().any(|item| item == "="));

    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    let source =
        ".data Person .name Str .age Int ;\n\n.def get ( Person -- Person )\n  1 >>\n;\n";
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
    let source = ".def double ( Int -- Int )\n  dup double\n;\n";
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
        "{\n  \"ply\": { \"language\": 3, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let lib = "..def kept ( Int -- Int )\n  dup drop\n;\n";
    let hidden = ".def kept ( Int -- Int )\n  dup drop\n;\n";
    let app = ".use \"Data/Lib\" kept ;\n\n..def go ( Int -- Int )\n  kept\n;\n";
    let other = "..def id ( Int -- Int )\n  dup drop\n;\n";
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
    let source = ".def broken ( Int -- Int )\n  dup\n;\n.def later ( Int -- Int )\n  dup drop\n;\n.def also ( Int -- Int )\n  swap\n;\n";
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
        "{\n  \"ply\": { \"language\": 3, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let host = "..def spare ( -- Num )\n  1\n;\n\n..def kept ( -- Num )\n  1\n;\n";
    let app = ".use \"Host\" spare kept ;\n\n..def go ( -- Num )\n  kept\n;\n";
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
    assert_eq!(diagnostics[0]["range"]["start"]["line"], 0);
    let column = app.lines().next().unwrap().find("spare").unwrap() as u64;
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
        "{\n  \"ply\": { \"language\": 3, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let good = "..def answer ( -- Num )\n  1\n;\n";
    let body = "..def answer ( -- Num )\n  2\n;\n";
    let scheme = "..def answer ( -- Str )\n  \"a\"\n;\n";
    let hidden = ".def answer ( -- Num )\n  1\n;\n";
    let broken = "..def answer ( -- Num )\n  [\n";
    let broken_more = "..def answer ( -- Num )\n  [ [\n";
    let app = ".use \"Data/Lib\" answer ;\n\n..def go ( -- Num )\n  answer\n;\n";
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

fn start_server() -> (
    Connection,
    thread::JoinHandle<Result<(), String>>,
    serde_json::Value,
) {
    let (server, client) = Connection::memory();
    let handle = thread::spawn(move || serve(server));
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(1),
            method: "initialize".to_string(),
            params: json!({ "processId": null, "capabilities": {} }),
        }))
        .unwrap();
    let Message::Response(init) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("initialize response")
    else {
        panic!("expected initialize response");
    };
    client
        .sender
        .send(Message::Notification(Notification {
            method: "initialized".to_string(),
            params: json!({}),
        }))
        .unwrap();
    (client, handle, init.result.unwrap())
}

fn stop_server(client: Connection, handle: thread::JoinHandle<Result<(), String>>) {
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(999),
            method: "shutdown".to_string(),
            params: json!(null),
        }))
        .unwrap();
    let _ = client.receiver.recv_timeout(Duration::from_secs(2));
    client
        .sender
        .send(Message::Notification(Notification {
            method: "exit".to_string(),
            params: json!(null),
        }))
        .unwrap();
    handle.join().unwrap().unwrap();
}

#[test]
fn recovers_after_syntax_and_signature_errors_and_checks_later_words() {
    let (client, handle, _) = start_server();
    // 1. Word 1 has a syntax error; word 2 is valid (must support hover);
    //    word 3 has a type error (must STILL be reported!).
    let syntax_source = concat!(
        ".def broken ( Int -- Int )\n",
        "  dup )\n",
        "\n",
        ".def healthy ( Int -- Int )\n",
        "  dup drop\n",
        ";\n",
        "\n",
        ".def alsoBad ( Int -- Int )\n",
        "  swap\n",
        ";\n",
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/RecoverSyntax.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": syntax_source,
                }
            }),
        }))
        .unwrap();
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 1);
    assert_eq!(published[0]["version"], 1);
    let diags = published[0]["diagnostics"].as_array().unwrap();
    assert!(
        diags.len() >= 2,
        "expected both syntax error in .broken and stack underflow in .alsoBad, got: {diags:?}"
    );
    assert!(
        diags
            .iter()
            .any(|d| d["message"].as_str().unwrap().contains("stack underflow")),
        "expected .alsoBad to still be typechecked after syntax error: {diags:?}"
    );

    let drop_at = syntax_source.find("drop").unwrap();
    let (line, character) = position(syntax_source, drop_at);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/hover".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/RecoverSyntax.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let Message::Response(hover) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("hover")
    else {
        panic!("expected hover response");
    };
    let hover_text = hover.result.unwrap()["contents"]["value"]
        .as_str()
        .unwrap()
        .to_string();
    assert!(hover_text.contains("Int Int\nInt"), "{hover_text}");

    // 2. Signature (`prepare`) error in word 1 must not stop checking word 2 and match arms.
    let sig_source = concat!(
        ".def badSig ( Nope -- Nope )\n",
        "  dup drop\n",
        ";\n",
        "\n",
        ".data Maybe a | Just a | Nothing ;\n",
        "\n",
        ".def badArms ( ( Maybe Int ) -- Int )\n",
        "  Just -> \"wrong\",\n",
        "  Nothing -> \"also wrong\"\n",
        ";\n",
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/RecoverSyntax.ply", "version": 2 },
                "contentChanges": [{ "text": sig_source }],
            }),
        }))
        .unwrap();
    let published = drain_diagnostics(&client);
    assert_eq!(published.len(), 1);
    assert_eq!(published[0]["version"], 2);
    let diags = published[0]["diagnostics"].as_array().unwrap();
    assert!(
        diags.len() >= 3,
        "expected unknown type + errors in BOTH match arms, got: {diags:?}"
    );
    assert!(
        diags
            .iter()
            .any(|d| d["message"].as_str().unwrap().contains("Nope")),
        "expected unknown type diagnostic for Nope, got: {diags:?}"
    );
    let mismatch_count = diags
        .iter()
        .filter(|d| d["message"].as_str().unwrap().contains("type mismatch"))
        .count();
    assert!(
        mismatch_count >= 2,
        "expected both broken match arms to report diagnostics, got: {diags:?}"
    );

    stop_server(client, handle);
}

#[test]
fn formats_documents_in_ply_v3_spaced_style() {
    let (client, handle, init) = start_server();
    assert_eq!(init["capabilities"]["documentFormattingProvider"], json!(true));

    let messy = ".def inc (Int--Int)\n1 add\n;\n";
    let expected = ".def inc ( Int -- Int )\n  1 add\n;\n";
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/Fmt.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": messy,
                }
            }),
        }))
        .unwrap();
    let _ = drain_diagnostics(&client);

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/formatting".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Fmt.ply" },
                "options": { "tabSize": 2, "insertSpaces": true },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("formatting")
    else {
        panic!("expected formatting response");
    };
    let edits = res.result.unwrap();
    let edits = edits.as_array().unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["newText"], expected);

    // Already formatted document returns no edits.
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Fmt.ply", "version": 2 },
                "contentChanges": [{ "text": expected }],
            }),
        }))
        .unwrap();
    let _ = drain_diagnostics(&client);

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/formatting".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Fmt.ply" },
                "options": { "tabSize": 2, "insertSpaces": true },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("formatting clean")
    else {
        panic!("expected formatting response");
    };
    assert!(res.result.unwrap().as_array().unwrap().is_empty());

    stop_server(client, handle);
}

#[test]
fn provides_document_symbols_and_scoped_references() {
    let (client, handle, init) = start_server();
    assert_eq!(init["capabilities"]["documentSymbolProvider"], json!(true));
    assert_eq!(init["capabilities"]["referencesProvider"], json!(true));

    let source = concat!(
        ".data Person .name Str .age Int ;\n",
        "\n",
        ".def greet ( Int -- Int )\n",
        "  .x :\n",
        "  x\n",
        ";\n",
        "\n",
        ".def other ( Int -- Int )\n",
        "  .x :\n",
        "  x greet\n",
        ";\n",
        "\n",
        ".test \"smoke\" < 1 > 1 greet ;\n",
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/Outline.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let _ = drain_diagnostics(&client);

    // Document symbols
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/documentSymbol".to_string(),
            params: json!({ "textDocument": { "uri": "file:///tmp/Outline.ply" } }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("documentSymbol")
    else {
        panic!("expected documentSymbol response");
    };
    let symbols = res.result.unwrap();
    let names: Vec<&str> = symbols
        .as_array()
        .unwrap()
        .iter()
        .map(|s| s["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, vec!["Person", "greet", "other", "\"smoke\""]);
    let person_children = symbols[0]["children"].as_array().unwrap();
    assert_eq!(person_children[0]["name"], "Person");
    let field_names: Vec<&str> = person_children[0]["children"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| f["name"].as_str().unwrap())
        .collect();
    assert_eq!(field_names, vec!["name", "age"]);

    // Module-level references for `greet` (decl + 2 uses = 3 with declaration, 2 without)
    let greet_use = source.find("x greet").unwrap() + 2;
    let (line, character) = position(source, greet_use);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/references".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Outline.ply" },
                "position": { "line": line, "character": character },
                "context": { "includeDeclaration": true },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("references with decl")
    else {
        panic!("expected references response");
    };
    assert_eq!(res.result.unwrap().as_array().unwrap().len(), 3);

    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(4),
            method: "textDocument/references".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Outline.ply" },
                "position": { "line": line, "character": character },
                "context": { "includeDeclaration": false },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("references without decl")
    else {
        panic!("expected references response");
    };
    assert_eq!(res.result.unwrap().as_array().unwrap().len(), 2);

    // Local `.x :` references stay scoped to `.greet` (2 hits: `.x` and `x`), NOT `.other`!
    let local_x = source.find("  x\n").unwrap() + 2;
    let (line, character) = position(source, local_x);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(5),
            method: "textDocument/references".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Outline.ply" },
                "position": { "line": line, "character": character },
                "context": { "includeDeclaration": true },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("local references")
    else {
        panic!("expected references response");
    };
    assert_eq!(res.result.unwrap().as_array().unwrap().len(), 2);

    stop_server(client, handle);
}

#[test]
fn completes_local_variables_and_instance_method_dot_without_double_dot() {
    let (client, handle, _) = start_server();
    let source = concat!(
        ".class Show a .show ( a -- Str ) ;\n",
        ".data Tag | Tag ;\n",
        ".impl Show Tag . ;\n",
        "\n",
        ".def useLocal ( Int -- Int )\n",
        "  .counter :\n",
        "  coun\n",
        ";\n",
    );
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didOpen".to_string(),
            params: json!({
                "textDocument": {
                    "uri": "file:///tmp/Comp.ply",
                    "languageId": "ply",
                    "version": 1,
                    "text": source,
                }
            }),
        }))
        .unwrap();
    let _ = drain_diagnostics(&client);

    // Complete after `.` inside `.impl Show Tag . ;` — textEdit must replace the `.`!
    let dot_after = source.find(". ;").unwrap() + 1;
    let (line, character) = position(source, dot_after);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(2),
            method: "textDocument/completion".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Comp.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("method completion")
    else {
        panic!("expected completion response");
    };
    let items = res.result.unwrap()["items"].as_array().unwrap().clone();
    let show = items
        .iter()
        .find(|i| i["label"] == "show")
        .expect("expected show completion");
    assert_eq!(show["filterText"], ".show");
    assert_eq!(show["textEdit"]["newText"], ".show");
    assert_eq!(
        show["textEdit"]["range"]["start"]["character"].as_u64().unwrap(),
        (character - 1) as u64,
        "must replace the leading `.` so editor does not produce `..show`"
    );
    assert_eq!(
        show["textEdit"]["range"]["end"]["character"].as_u64().unwrap(),
        character as u64
    );

    // Complete local variable `.counter :` inside `.useLocal`
    let local_at = source.rfind("coun").unwrap() + 4;
    let (line, character) = position(source, local_at);
    client
        .sender
        .send(Message::Request(Request {
            id: RequestId::from(3),
            method: "textDocument/completion".to_string(),
            params: json!({
                "textDocument": { "uri": "file:///tmp/Comp.ply" },
                "position": { "line": line, "character": character },
            }),
        }))
        .unwrap();
    let Message::Response(res) = client
        .receiver
        .recv_timeout(Duration::from_secs(2))
        .expect("local completion")
    else {
        panic!("expected completion response");
    };
    let items = res.result.unwrap()["items"].as_array().unwrap().clone();
    let counter = items
        .iter()
        .find(|i| i["label"] == "counter")
        .expect("expected local variable `counter` in completions");
    assert_eq!(counter["detail"], "local variable");

    stop_server(client, handle);
}

#[test]
fn completion_cache_tracks_open_buffer_edits_and_disk_reverts() {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root =
        std::env::temp_dir().join(format!("plylang-ls-cache-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(root.join("src")).unwrap();
    std::fs::write(
        root.join("package.json"),
        "{\n  \"ply\": { \"language\": 3, \"source\": \"src\", \"out\": \"dist\" }\n}\n",
    )
    .unwrap();
    let lib_v1 = "..def alpha ( Int -- Int ) dup drop ;\n";
    let lib_v2 = "..def alpha ( Int -- Int ) dup drop ;\n..def beta ( Int -- Int ) dup drop ;\n";
    let app = ".use \"Lib\" .L ;\n\n.def go ( Int -- Int )\n  L/\n;\n";
    std::fs::write(root.join("src/Lib.ply"), lib_v1).unwrap();
    std::fs::write(root.join("src/App.ply"), app).unwrap();
    let lib_uri = url::Url::from_file_path(root.join("src/Lib.ply"))
        .unwrap()
        .to_string();
    let app_uri = url::Url::from_file_path(root.join("src/App.ply"))
        .unwrap()
        .to_string();

    let (client, handle, _) = start_server();
    for (uri, text) in [(&lib_uri, lib_v1), (&app_uri, app)] {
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
        let _ = drain_diagnostics(&client);
    }

    let ask_completion = |id: i32| -> Vec<String> {
        client
            .sender
            .send(Message::Request(Request {
                id: RequestId::from(id),
                method: "textDocument/completion".to_string(),
                params: json!({
                    "textDocument": { "uri": app_uri },
                    "position": { "line": 3, "character": 4 },
                }),
            }))
            .unwrap();
        loop {
            let msg = client
                .receiver
                .recv_timeout(Duration::from_secs(2))
                .expect("completion response");
            if let Message::Response(res) = msg {
                if res.id == RequestId::from(id) {
                    return res.result.unwrap()["items"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|i| i["label"].as_str().unwrap().to_string())
                        .collect();
                }
            }
        }
    };

    assert_eq!(ask_completion(2), vec!["alpha"]);

    // Edit Lib.ply in memory and immediately request completion in App.ply.
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didChange".to_string(),
            params: json!({
                "textDocument": { "uri": lib_uri, "version": 2 },
                "contentChanges": [{ "text": lib_v2 }],
            }),
        }))
        .unwrap();
    assert_eq!(ask_completion(3), vec!["alpha", "beta"]);
    let _ = drain_diagnostics(&client);

    // Closing Lib.ply reverts completions to disk contents (`lib_v1`).
    client
        .sender
        .send(Message::Notification(Notification {
            method: "textDocument/didClose".to_string(),
            params: json!({ "textDocument": { "uri": lib_uri } }),
        }))
        .unwrap();
    let _ = drain_diagnostics(&client);
    assert_eq!(ask_completion(4), vec!["alpha"]);

    stop_server(client, handle);
    let _ = std::fs::remove_dir_all(&root);
}
