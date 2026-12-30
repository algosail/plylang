use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use super::{
    build, build_exports, build_with, check_buffer, check_package, compile, compile_with,
    load_provider, provider_file, relative_specifier, BuildFlags, CompileFlags,
};

struct Temp(PathBuf);

impl Temp {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir()
            .join(format!("plylang-{label}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn write(&self, rel: &str, text: &str) {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, text).unwrap();
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn check_buffer_accepts_polymorphic_call_with_an_import() {
    let temp = Temp::new("polymorphic-call");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Lib": { "ply": "./dist/Data/Lib.d.ply", "import": "./dist/Data/Lib.js" }, "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#,
        ),
    );
    temp.write(
        "src/Data/Lib.ply",
        r#"..def id ( Num -- Num ) dup drop ;
"#,
    );
    let source = r#".use "Data/Lib" id ;

..def test ( a (a -- Bool) -- a (a -- Bool) Bool ) dup2 call ;

..def testCons ( a (a -- Bool) -- Bool ) cons call ;
"#;
    temp.write("src/App.ply", source);
    super::check_buffer(&temp.0.join("src/App.ply"), source)
        .unwrap_or_else(|error| panic!("{}", error.render("App.ply", source)));
}

#[test]
fn check_buffer_accepts_an_imported_constructor() {
    let temp = Temp::new("buffer");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Maybe": { "ply": "./dist/Data/Maybe.d.ply", "import": "./dist/Data/Maybe.js" }"#,
        ),
    );
    temp.write(
        "src/Data/Maybe.ply",
        "..data Maybe a | Nothing | Just a ;\n",
    );
    let source =
        ".use \"Data/Maybe\" Maybe Just ;\n\n..def wrap ( a. a -- (Maybe a) ) Just ;\n";
    temp.write("src/App.ply", source);
    let path = temp.0.join("src/App.ply");
    super::check_buffer(&path, source)
        .unwrap_or_else(|error| panic!("{}", error.render("App.ply", source)));
    let outside = super::check_buffer(
        std::path::Path::new("/definitely/not/a/ply/package/App.ply"),
        source,
    )
    .unwrap_err();
    assert_eq!(outside.message, "undefined type Maybe");
}

#[test]
fn check_buffer_reports_a_dependency_parse_error() {
    let temp = Temp::new("dep-parse");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Maybe": { "ply": "./dist/Data/Maybe.d.ply", "import": "./dist/Data/Maybe.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write("src/Data/Maybe.ply", "..def f ( Int -- Int ) [ 1\n");
    let source = ".use \"Data/Maybe\" f ;\n\n..def use ( Int -- Int ) f ;\n";
    temp.write("src/App.ply", source);
    let error = super::check_buffer(&temp.0.join("src/App.ply"), source).unwrap_err();
    assert_eq!(error.code, "PL0051");
    let maybe = temp.0.join("src/Data/Maybe.ply");
    assert!(
        error.message.contains(&maybe.display().to_string()),
        "{}",
        error.message
    );
    assert!(
        error.message.contains("unterminated quotation"),
        "{}",
        error.message
    );
}

#[test]
fn open_text_hides_an_export_from_an_importer() {
    let temp = Temp::new("open-export");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Lib": { "ply": "./dist/Data/Lib.d.ply", "import": "./dist/Data/Lib.js" },
    "./Data/Mid": { "ply": "./dist/Data/Mid.d.ply", "import": "./dist/Data/Mid.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Data/Lib.ply",
        "..def kept ( Int -- Int ) dup drop ;\n",
    );
    temp.write(
        "src/Data/Mid.ply",
        "..use \"Data/Lib\" kept ;\n\n.def pass ( Int -- Int ) kept ;\n",
    );
    let app = ".use \"Data/Lib\" kept ;\n\n..def go ( Int -- Int ) kept ;\n";
    temp.write("src/App.ply", app);
    let app_path = temp.0.join("src/App.ply");
    let lib_path = temp.0.join("src/Data/Lib.ply");
    let mid_path = temp.0.join("src/Data/Mid.ply");
    super::check_buffer(&app_path, app)
        .unwrap_or_else(|error| panic!("{}", error.render("App.ply", app)));
    let hidden = ".def kept ( Int -- Int ) dup drop ;\n";
    let notes = super::buffer_notes_open(&app_path, app, &[(&lib_path, hidden)]);
    let error = notes.error.expect("missing export");
    assert_eq!(error.code, "PL0091", "{}", error.message);
    assert!(error.message.contains("kept"), "{}", error.message);
    let lib = fs::canonicalize(&lib_path).unwrap();
    assert!(notes.deps.contains(&lib), "{:?}", notes.deps);

    let through = ".use \"Data/Mid\" kept ;\n\n..def go ( Int -- Int ) kept ;\n";
    temp.write("src/App.ply", through);
    let notes = super::buffer_notes_open(&app_path, through, &[(&lib_path, hidden)]);
    let error = notes.error.expect("re-export lost kept");
    assert_eq!(error.code, "PL0091", "{}", error.message);
    let mid = fs::canonicalize(&mid_path).unwrap();
    assert!(notes.deps.contains(&lib), "{:?}", notes.deps);
    assert!(notes.deps.contains(&mid), "{:?}", notes.deps);
}

#[test]
fn a_body_error_keeps_the_surface_and_a_parse_error_drops_it() {
    let temp = Temp::new("surface-key");
    temp.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    let good = "..def answer ( -- Num ) 1 ;\n";
    let body = "..def answer ( -- Num ) \"no\" ;\n";
    let helper = ".def helper ( -- Num ) 1 ;\n\n..def answer ( -- Num ) helper ;\n";
    let helper_body =
        ".def helper ( -- Num ) 2 ;\n\n..def answer ( -- Num ) helper ;\n";
    let scheme = "..def answer ( -- Str ) \"a\" ;\n";
    let broken = "..def answer ( -- Num ) [\n";
    let path = temp.0.join("src/App.ply");
    temp.write("src/App.ply", good);
    let ok = super::buffer_notes(&path, good);
    assert!(ok.errors.is_empty(), "{:?}", ok.errors);
    let key = ok.surface.clone().expect("surface");
    let bad_body = super::buffer_notes(&path, body);
    assert!(
        bad_body
            .errors
            .iter()
            .any(|error| error.message.contains("type mismatch")),
        "{:?}",
        bad_body.errors
    );
    assert_eq!(bad_body.surface.as_deref(), Some(key.as_str()));
    let private = super::buffer_notes(&path, helper);
    let private_body = super::buffer_notes(&path, helper_body);
    assert_eq!(private.surface.as_deref(), Some(key.as_str()));
    assert_eq!(private.surface, private_body.surface);
    let changed = super::buffer_notes(&path, scheme);
    assert_ne!(changed.surface.as_deref(), Some(key.as_str()));
    let unparsed = super::buffer_notes(&path, broken);
    assert!(unparsed.surface.is_none(), "{:?}", unparsed.errors);
}

#[test]
fn an_importer_keeps_the_last_surface_while_a_dependency_does_not_check() {
    let temp = Temp::new("stale-surface");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Lib": { "ply": "./dist/Data/Lib.d.ply", "import": "./dist/Data/Lib.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    let good = "..def answer ( -- Num ) 1 ;\n";
    let broken = "..def answer ( -- Num ) [\n";
    temp.write("src/Data/Lib.ply", good);
    let app = ".use \"Data/Lib\" answer ;\n\n..def go ( -- Num ) answer ;\n";
    temp.write("src/App.ply", app);
    let app_path = temp.0.join("src/App.ply");
    let lib_path = temp.0.join("src/Data/Lib.ply");
    super::check_buffer(&app_path, app)
        .unwrap_or_else(|error| panic!("{}", error.render("App.ply", app)));
    let fault_diag = crate::parse(broken, crate::ParseMode::Source).unwrap_err();
    let fault = super::OpenFault {
        span: fault_diag.span,
        message: fault_diag.message.clone(),
    };
    let notes = super::buffer_notes_editor(
        &app_path,
        app,
        &[super::OpenText {
            path: &lib_path,
            text: broken,
            checked: Some(good),
            fault: Some(&fault),
        }],
    );
    assert!(notes.errors.is_empty(), "{:?}", notes.errors);
    assert!(notes.surface.is_some());
    let hint = notes
        .hints
        .iter()
        .find(|hint| hint.message.contains("does not check"))
        .expect("hint");
    assert_eq!(hint.message, "Data/Lib does not check");
    assert!(!hint.unnecessary);
    let related = hint.related.as_ref().expect("jump");
    let lib = fs::canonicalize(&lib_path).unwrap();
    assert_eq!(related.path, lib.display().to_string());
    assert_eq!(related.span, fault.span);
    assert_eq!(related.message, fault.message);
    let use_at = app.rfind("answer").unwrap();
    assert!(
        notes
            .sites
            .iter()
            .any(|site| site.span.start as usize == use_at),
        "{:?}",
        notes.sites
    );
}

#[test]
fn a_removed_export_points_at_the_module_that_dropped_it() {
    let temp = Temp::new("export-jump");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Lib": { "ply": "./dist/Data/Lib.d.ply", "import": "./dist/Data/Lib.js" },
    "./Data/Mid": { "ply": "./dist/Data/Mid.d.ply", "import": "./dist/Data/Mid.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    let hidden =
        "..def other ( Int -- Int ) dup drop ;\n\n.def kept ( Int -- Int ) dup drop ;\n";
    temp.write(
        "src/Data/Lib.ply",
        "..def kept ( Int -- Int ) dup drop ;\n\n..def other ( Int -- Int ) dup drop ;\n",
    );
    temp.write(
        "src/Data/Mid.ply",
        "..use \"Data/Lib\" kept ;\n\n.def pass ( Int -- Int ) dup drop ;\n",
    );
    let direct =
        ".use \"Data/Lib\" kept other ;\n\n..def go ( Int -- Int ) other ;\n";
    let app_path = temp.0.join("src/App.ply");
    let lib_path = temp.0.join("src/Data/Lib.ply");
    let mid_path = temp.0.join("src/Data/Mid.ply");
    temp.write("src/App.ply", direct);
    let notes = super::buffer_notes_open(&app_path, direct, &[(&lib_path, hidden)]);
    let error = notes.error.expect("missing kept");
    assert_eq!(error.code, "PL0091");
    assert_eq!(error.message, ".use \"Data/Lib\" does not export kept");
    let kept_at = direct.find("kept").unwrap();
    assert_eq!(error.span.start as usize, kept_at);
    assert_eq!(error.span.end as usize, kept_at + 4);
    let lib = fs::canonicalize(&lib_path).unwrap();
    let related = error.related.as_ref().expect("jump");
    assert_eq!(related.path, lib.display().to_string());
    assert_eq!(related.message, "does not export kept");
    assert_eq!(related.span.start as usize, hidden.find("..def").unwrap());
    let other_at = direct.rfind("other").unwrap();
    assert!(
        notes
            .sites
            .iter()
            .any(|site| site.span.start as usize == other_at),
        "{:?}",
        notes.sites
    );
    assert!(notes.surface.is_some());

    let through = ".use \"Data/Mid\" kept ;\n\n..def go ( Int -- Int ) dup drop ;\n";
    temp.write("src/App.ply", through);
    let notes = super::buffer_notes_open(&app_path, through, &[(&lib_path, hidden)]);
    let error = notes.error.expect("re-export lost kept");
    assert!(
        error.message.contains("does not export kept"),
        "{}",
        error.message
    );
    assert!(error.message.contains("Data/Mid"), "{}", error.message);
    let related = error.related.as_ref().expect("jump");
    assert_eq!(related.path, lib.display().to_string());
    let mid = fs::canonicalize(&mid_path).unwrap();
    assert_ne!(related.path, mid.display().to_string());
    let dup_at = through.rfind("dup").unwrap();
    assert!(
        notes
            .sites
            .iter()
            .any(|site| site.span.start as usize == dup_at),
        "{:?}",
        notes.sites
    );
}

#[test]
fn check_buffer_reports_a_dependency_read_error() {
    use std::os::unix::fs::PermissionsExt;

    let temp = Temp::new("dep-read");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Maybe": { "ply": "./dist/Data/Maybe.d.ply", "import": "./dist/Data/Maybe.js" }"#,
        ),
    );
    let maybe = temp.0.join("src/Data/Maybe.ply");
    temp.write("src/Data/Maybe.ply", ".data Maybe a | Nothing | Just a ;\n");
    let mut perms = fs::metadata(&maybe).unwrap().permissions();
    perms.set_mode(0o000);
    fs::set_permissions(&maybe, perms).unwrap();
    let source = ".use \"Data/Maybe\" Maybe ;\n\n..def use ( a. -- (Maybe a) ) Nothing ;\n";
    let error = super::check_buffer(&temp.0.join("src/App.ply"), source).unwrap_err();
    let mut perms = fs::metadata(&maybe).unwrap().permissions();
    perms.set_mode(0o644);
    fs::set_permissions(&maybe, perms).unwrap();
    assert_eq!(error.code, "PL0112", "{}", error.message);
    assert!(
        error.message.contains(&maybe.display().to_string()),
        "{}",
        error.message
    );
}

#[test]
fn check_writes_nothing_and_js_prints_one_module() {
    let temp = Temp::new("check-js");
    temp.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    temp.write("src/App.ply", "..def id ( Int -- Int ) dup drop ;\n");
    temp.write(
        "src/Broken.ply",
        "..def bad ( Int -- Int ) \"no\" ;\n",
    );
    let app = temp.0.join("src/App.ply");
    let js = super::javascript_file(&app).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist").exists());
    super::check_package(&temp.0).unwrap_err();
    assert!(!temp.0.join("dist").exists());
    fs::remove_file(temp.0.join("src/Broken.ply")).unwrap();
    super::check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist").exists());
    super::build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert_eq!(js, written);

    let lone = Temp::new("snippet");
    lone.write("Id.ply", ".def id ( Int -- Int ) dup drop ;\n");
    let snippet = super::javascript_file(&lone.0.join("Id.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(snippet.contains("id"), "{snippet}");
    assert!(!snippet.contains("import "), "{snippet}");
}

#[test]
fn build_drops_an_unused_import_and_skips_an_empty_module() {
    let temp = Temp::new("unused-import");
    temp.write(
        "package.json",
        "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"Boot\" },\n  \"exports\": {\n    \"./Time\": { \"ply\": \"./dist/Time.d.ply\", \"import\": \"./dist/Time.js\" },\n    \"./App\": { \"ply\": \"./dist/App.d.ply\", \"import\": \"./dist/App.js\", \"default\": \"./dist/App.js\" }\n  }\n}\n",
    );
    temp.write(
        "src/Host.ply",
        "..data Box | Box ;\n\n..def answer ( -- Num ) 1 ;\n\n..def spare ( -- Num ) 1 ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Host\" answer spare ;\n\n.def step ( Num -- Num ) dup drop ;\n\n..def use ( -- Num ) answer step ;\n\n.test \"spare\" < 1 > spare ;\n",
    );
    temp.write("src/Face.ply", "..use \"Host\" spare ;\n");
    temp.write("src/Time.ply", ".use \"Host\" Box ;\n\n..alias Time = Box ;\n");
    temp.write(
        "src/Class.ply",
        "..class Mappable f .map ( (f a) (a -- b) -- (f b) ) ;\n",
    );
    temp.write(
        "src/Checks.ply",
        ".use \"Host\" answer ;\n\n.def helper ( -- Num ) answer ;\n\n.data Note | Note ;\n\n.test \"kept\" < 1 > helper ;\n",
    );
    temp.write("src/Program.ply", ".run unit drop ;\n");
    temp.write("src/Place.ply", ".val cell ( Num ) 1 ;\n");
    temp.write("src/Boot.ply", ".def boot ( -- Num ) 1 ;\n");
    temp.write("dist/Time.js", "stale\n");
    temp.write("dist/Checks.js", "stale\n");
    temp.write("dist/Class.js", "stale\n");
    let original = fs::read_to_string(temp.0.join("package.json")).unwrap();
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );

    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(app.contains("import { answer }"), "{app}");
    assert!(!app.contains("spare"), "{app}");
    assert!(app.contains("function step"), "{app}");
    assert!(app.contains("export function use"), "{app}");
    assert!(!app.contains("ply_check_"), "{app}");
    let face = fs::read_to_string(temp.0.join("dist/Face.js")).unwrap();
    assert!(
        face.contains("export { spare } from \"./Host.js\";"),
        "{face}"
    );
    assert!(!face.contains("import {"), "{face}");
    assert!(!temp.0.join("dist/Time.js").is_file());
    let time = fs::read_to_string(temp.0.join("dist/Time.d.ply")).unwrap();
    assert!(time.contains("Time"), "{time}");
    assert!(time.contains("Box"), "{time}");
    assert!(!temp.0.join("dist/Class.js").is_file());
    assert!(temp.0.join("dist/Class.d.ply").is_file());
    assert!(!temp.0.join("dist/Checks.js").is_file());
    assert!(!temp.0.join("dist/Checks.d.ply").is_file());
    let program = fs::read_to_string(temp.0.join("dist/Program.js")).unwrap();
    assert!(program.contains("function ply$init"), "{program}");
    assert!(program.contains("ply$init();"), "{program}");
    assert!(!temp.0.join("dist/Program.d.ply").is_file());
    assert!(temp.0.join("dist/Place.js").is_file());
    assert!(!temp.0.join("dist/Place.d.ply").is_file());
    assert!(temp.0.join("dist/Boot.js").is_file());
    assert!(!temp.0.join("dist/Boot.d.ply").is_file());
    assert!(temp.0.join("dist/Host.js").is_file());

    let report = crate::test_run::test_package(&temp.0, "**/*.ply")
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!report.failed(), "{report:?}");
    assert_eq!(report.files.len(), 2);
    assert!(!temp.0.join("dist/Checks.js").is_file());
    assert!(!temp.0.join("dist/Time.js").is_file());

    let flags = BuildFlags {
        exports: true,
        export_check: true,
        ..BuildFlags::default()
    };
    let drift =
        build_with(&temp.0, &flags).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(drift);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(temp.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    let exports = value.get("exports").unwrap();
    assert!(
        exports.get("./Time").unwrap().get("import").is_none(),
        "{written}"
    );
    assert_eq!(
        exports["./Time"]["ply"].as_str(),
        Some("./dist/Time.d.ply"),
        "{written}"
    );
    assert_eq!(
        exports["./App"]["import"].as_str(),
        Some("./dist/App.js"),
        "{written}"
    );
    assert_eq!(
        exports["./App"]["default"].as_str(),
        Some("./dist/App.js"),
        "{written}"
    );
    assert!(
        exports.get("./Class").unwrap().get("import").is_none(),
        "{written}"
    );
    assert_eq!(
        exports["./Host"]["import"].as_str(),
        Some("./dist/Host.js"),
        "{written}"
    );
    assert_eq!(
        exports["./Face"]["import"].as_str(),
        Some("./dist/Face.js"),
        "{written}"
    );
    for name in ["./Checks", "./Program", "./Place", "./Boot", "."] {
        assert!(exports.get(name).is_none(), "{name} in {written}");
    }
    let settled =
        build_with(&temp.0, &flags).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!settled);
}

#[test]
fn build_removes_a_module_whose_source_is_gone() {
    let temp = Temp::new("gone-module");
    temp.write(
        "package.json",
        "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3 }\n}\n",
    );
    temp.write("src/Keep.ply", "..def id ( Int -- Int ) dup drop ;\n");
    temp.write("src/Bad.ply", "..def bad ( Int -- Int ) \"no\" ;\n");
    temp.write("dist/Keep.js", "stale\n");
    temp.write("dist/Gone.js", "stale\n");
    temp.write("dist/Gone.d.ply", "stale\n");
    temp.write("dist/Words/Sort.js", "stale\n");
    temp.write("dist/Words/Sort.d.ply", "stale\n");
    temp.write("dist/script.js", "page\n");
    temp.write("dist/note.txt", "keep\n");
    temp.write("dist/Data/helper.js", "keep\n");
    build(&temp.0).unwrap_err();
    assert!(temp.0.join("dist/Gone.js").is_file());
    assert!(temp.0.join("dist/Words/Sort.js").is_file());
    fs::remove_file(temp.0.join("src/Bad.ply")).unwrap();
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let keep = fs::read_to_string(temp.0.join("dist/Keep.js")).unwrap();
    assert!(keep.contains("export function id"), "{keep}");
    assert!(temp.0.join("dist/Keep.d.ply").is_file());
    assert!(!temp.0.join("dist/Gone.js").exists());
    assert!(!temp.0.join("dist/Gone.d.ply").exists());
    assert!(!temp.0.join("dist/Words").exists());
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/script.js")).unwrap(),
        "page\n"
    );
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/note.txt")).unwrap(),
        "keep\n"
    );
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/Data/helper.js")).unwrap(),
        "keep\n"
    );
    assert!(temp.0.join("dist").is_dir());
}

#[test]
fn build_exports_rewrites_the_exports_field() {
    let temp = Temp::new("exports");
    let original = "{\n  \"name\": \"@algosail/b\",\n  \"description\": \"say \\\"hi\\\"\",\n  \"type\": \"module\",\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 },\n  \"exports\": {\n    \"./Old\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" }\n  }\n}\n";
    temp.write("package.json", original);
    temp.write(
        "src/App.ply",
        ".use \"Data/Num\" add ;\n\n..def twice ( Int -- Int ) dup add ;\n",
    );
    temp.write(
        "src/Data/Num.ply",
        "..def add ( Int Int -- Int ) drop ;\n",
    );
    temp.write(
        "src/Hidden.ply",
        ".def step ( Int -- Int ) dup drop ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    assert!(temp.0.join("dist/Data/Num.js").is_file());

    build_exports(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let expected = "{\n  \"name\": \"@algosail/b\",\n  \"description\": \"say \\\"hi\\\"\",\n  \"type\": \"module\",\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 },\n  \"exports\": {}\n}\n";
    let written = fs::read_to_string(temp.0.join("package.json")).unwrap();
    assert_eq!(written, expected);
    assert!(!written.contains("Hidden"), "{written}");
    build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_modules: vec!["Data/Num".to_string()],
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let named = fs::read_to_string(temp.0.join("package.json")).unwrap();
    assert!(named.contains("./Data/Num"), "{named}");
    assert!(!named.contains("./Hidden"), "{named}");
    assert!(!named.contains("./App"), "{named}");
    build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let all = fs::read_to_string(temp.0.join("package.json")).unwrap();
    assert!(all.contains("./App"), "{all}");
    assert!(all.contains("./Data/Num"), "{all}");
    assert!(!all.contains("./Hidden"), "{all}");
    assert!(temp.0.join("dist/App.js").is_file());
    assert!(temp.0.join("dist/Data/Num.d.ply").is_file());
    assert!(!temp.0.join("dist/Hidden.js").is_file());
    assert!(!temp.0.join("dist/Hidden.d.ply").is_file());
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        all
    );

    let fresh = Temp::new("exports-fresh");
    let bare = "{\n  \"name\": \"@algosail/shelf\",\n  \"ply\": { \"source\": \"src\", \"out\": \"out\", \"language\": 3 }\n}\n";
    fresh.write("package.json", bare);
    fresh.write(
        "src/Age.ply",
        "..def older ( Int -- Int ) dup drop ;\n",
    );
    build_exports(&fresh.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(fresh.0.join("package.json")).unwrap(),
        bare
    );
    build_with(
        &fresh.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(fresh.0.join("package.json")).unwrap(),
        "{\n  \"name\": \"@algosail/shelf\",\n  \"ply\": { \"source\": \"src\", \"out\": \"out\", \"language\": 3 },\n  \"exports\": {\n    \"./Age\": {\n      \"ply\": \"./out/Age.d.ply\",\n      \"import\": \"./out/Age.js\"\n    }\n  }\n}\n"
    );
    assert!(fresh.0.join("out/Age.js").is_file());

    let empty = Temp::new("exports-empty");
    empty.write(
        "package.json",
        "{\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    fs::create_dir(empty.0.join("src")).unwrap();
    let empty_text = fs::read_to_string(empty.0.join("package.json")).unwrap();
    build_exports(&empty.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(empty.0.join("package.json")).unwrap(),
        empty_text
    );

    let broken = Temp::new("exports-broken");
    let untouched =
        "{\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n";
    broken.write("package.json", untouched);
    broken.write("src/Bad.ply", "..def bad ( Int -- Int ) \"no\" ;\n");
    build_exports(&broken.0).unwrap_err();
    assert_eq!(
        fs::read_to_string(broken.0.join("package.json")).unwrap(),
        untouched
    );
    assert!(!broken.0.join("dist").exists());
}

fn package_json(exports: &str) -> String {
    format!(
        r#"{{
  "name": "@algosail/b",
  "type": "module",
  "ply": {{ "source": "src", "foreign": "foreign", "out": "dist", "language": 3 }},
  "exports": {{ {exports} }}
}}"#,
    )
}

#[test]
fn an_instance_word_comes_from_the_selected_module() {
    let temp = Temp::new("instance-home");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./A": { "ply": "./dist/A.d.ply", "import": "./dist/A.js" },
    "./B": { "ply": "./dist/B.d.ply", "import": "./dist/B.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/A.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n",
    );
    temp.write(
        "src/B.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop false ;\n\n.impl Eq Int .eq eqInt ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"B\" Eq eq ;\n\n..def use ( Int Int -- Bool ) eq ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(js.contains("from \"./B.js\""), "{js}");
    assert!(!js.contains("from \"./A.js\""), "{js}");
    node(
        &temp.0,
        "import { use } from \"./dist/App.js\";\nif (use(1n, 2n) !== false) throw new Error(\"home\");\n",
    );
}

#[test]
fn build_exports_keeps_a_surrogate_and_replaces_the_last_exports() {
    let emoji = Temp::new("exports-emoji");
    emoji.write(
        "package.json",
        "{\n  \"name\": \"\\ud83d\\ude00\",\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    emoji.write("src/App.ply", "..def id ( Int -- Int ) dup drop ;\n");
    build_exports(&emoji.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(emoji.0.join("package.json")).unwrap();
    assert!(written.contains("\\ud83d\\ude00"), "{written}");

    let last = Temp::new("exports-last");
    last.write(
        "package.json",
        "{\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 },\n  \"exports\": { \"./Old\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" } },\n  \"name\": \"shelf\",\n  \"exports\": { \"./Older\": { \"ply\": \"./dist/Older.d.ply\", \"import\": \"./dist/Older.js\" } }\n}\n",
    );
    last.write("src/App.ply", "..def id ( Int -- Int ) dup drop ;\n");
    build_exports(&last.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(last.0.join("package.json")).unwrap();
    assert!(written.contains("./Old"), "{written}");
    assert!(!written.contains("./Older"), "{written}");
    assert!(!written.contains("./App"), "{written}");
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    let keys: Vec<_> = value
        .get("exports")
        .and_then(|exports| exports.as_object())
        .unwrap()
        .keys()
        .cloned()
        .collect();
    assert!(keys.is_empty(), "{written}");
}

#[test]
fn build_rejects_one_data_name_from_two_files() {
    let temp = Temp::new("two-box");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" },
    "./Data/Other": { "ply": "./dist/Data/Other.d.ply", "import": "./dist/Data/Other.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Data/Num.ply",
        "..data Box a | Mk .one a .two a ;\n",
    );
    temp.write(
        "src/Data/Other.ply",
        "..data Box a | Box a ;\n\n..def wrap ( a. a -- (Box a) ) Box ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Data/Num\" Mk ;\n.use \"Data/Other\" wrap ;\n\n..def id ( Int -- Int ) dup drop ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.message, "duplicate definition Box");

    let again = Temp::new("same-box");
    again.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    again.write(
        "src/Data/Num.ply",
        "..data Box a | Mk .one a .two a ;\n",
    );
    again.write(
        "src/App.ply",
        ".use \"Data/Num\" Box ;\n.use \"Data/Num\" Mk ;\n\n..def pair ( a. a a -- (Box a) ) Mk ;\n",
    );
    build(&again.0).unwrap_or_else(|error| panic!("{}", error.render()));
}

#[test]
fn a_missing_foreign_file_is_an_io_error() {
    let temp = Temp::new("foreign-missing");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" }"#,
        ),
    );
    temp.write(
        "src/Data/Num.ply",
        "..foreign add ( Int Int -- Int ) ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0112", "{}", error.message);
    assert!(
        error.message.contains("foreign/Data/Num.js"),
        "{}",
        error.message
    );
}

#[test]
fn relative_js_specifiers() {
    assert_eq!(
        relative_specifier(
            std::path::Path::new("dist/App.js"),
            std::path::Path::new("dist/Data/Num.js")
        ),
        "./Data/Num.js"
    );
    assert_eq!(
        relative_specifier(
            std::path::Path::new("dist/Data/Maybe.js"),
            std::path::Path::new("dist/Data/Either.js")
        ),
        "./Either.js"
    );
    assert_eq!(
        relative_specifier(
            std::path::Path::new("dist/Data/Num.js"),
            std::path::Path::new("src/Data/Num.js")
        ),
        "../../src/Data/Num.js"
    );
}

#[test]
fn package_b_calls_package_a_under_node() {
    let temp = Temp::new("ab");
    temp.write(
        "node_modules/@algosail/a/package.json",
        r#"{
  "name": "@algosail/a",
  "type": "module",
  "exports": {
    "./Data/Num": {
      "ply": "./dist/Data/Num.d.ply",
      "import": "./dist/Data/Num.js"
    }
  }
}"#,
    );
    temp.write(
        "node_modules/@algosail/a/dist/Data/Num.d.ply",
        ".language 3 ;\n\n..foreign add ( (Int) (Int) -- Int ) ;\n",
    );
    temp.write(
        "node_modules/@algosail/a/dist/Data/Num.js",
        "export function add(a, b) { return a + b; }\n",
    );
    temp.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    temp.write(
        "src/App.ply",
        ".use \"@algosail/a/Data/Num\" add ;\n\n..def twice ( Int -- Int ) dup add ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        js.contains("import { add } from \"@algosail/a/Data/Num\";"),
        "{js}"
    );
    let iface = fs::read_to_string(temp.0.join("dist/App.d.ply")).unwrap();
    assert!(iface.starts_with(".language 3 ;\n"), "{iface}");
    assert!(!iface.contains("module "), "{iface}");
    assert!(iface.contains(".use \"@algosail/a/Data/Num\" add ;"), "{iface}");
    assert!(iface.contains("..def twice ( Int -- Int ) ;"), "{iface}");
    assert!(!iface.contains("dup add"), "{iface}");
    node(
        &temp.0,
        "import { twice } from \"./dist/App.js\";\nif (twice(21n) !== 42n) throw new Error(String(twice(21n)));\n",
    );
}

#[test]
fn an_alias_and_a_rename_import_under_node() {
    let temp = Temp::new("alias");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Bus": { "ply": "./dist/Data/Bus.d.ply", "import": "./dist/Data/Bus.js" },
    "./Alias": { "ply": "./dist/Alias.d.ply", "import": "./dist/Alias.js" },
    "./Rename": { "ply": "./dist/Rename.d.ply", "import": "./dist/Rename.js" },
    "./Again": { "ply": "./dist/Again.d.ply", "import": "./dist/Again.js" }
"#,
        ),
    );
    temp.write(
        "src/Data/Bus.ply",
        "..def send ( Int -- Int ) dup drop ;\n",
    );
    temp.write(
        "src/Alias.ply",
        ".use \"Data/Bus\" .Bus ;\n\n..def use ( Int -- Int ) Bus/send ;\n",
    );
    temp.write(
        "src/Rename.ply",
        ".use \"Data/Bus\" send .busSend ;\n\n..def use ( Int -- Int ) busSend ;\n",
    );
    temp.write(
        "src/Again.ply",
        "..use \"Data/Bus\" send .busSend ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let alias = fs::read_to_string(temp.0.join("dist/Alias.js")).unwrap();
    assert!(
        alias.contains("import { send as Bus$send } from \"./Data/Bus.js\";"),
        "{alias}"
    );
    let alias_iface = fs::read_to_string(temp.0.join("dist/Alias.d.ply")).unwrap();
    assert!(
        alias_iface.contains(".use \"Data/Bus\" .Bus ;"),
        "{alias_iface}"
    );
    let rename = fs::read_to_string(temp.0.join("dist/Rename.js")).unwrap();
    assert!(
        rename.contains("import { send as busSend } from \"./Data/Bus.js\";"),
        "{rename}"
    );
    let rename_iface = fs::read_to_string(temp.0.join("dist/Rename.d.ply")).unwrap();
    assert!(
        rename_iface.contains(".use \"Data/Bus\" send .busSend ;"),
        "{rename_iface}"
    );
    let again = fs::read_to_string(temp.0.join("dist/Again.js")).unwrap();
    assert!(
        again.contains("export { send as busSend } from \"./Data/Bus.js\";"),
        "{again}"
    );
    node(
        &temp.0,
        "import { use as aliased } from \"./dist/Alias.js\";\nimport { use as renamed } from \"./dist/Rename.js\";\nimport { busSend } from \"./dist/Again.js\";\nif (aliased(1n) !== 1n) throw new Error(String(aliased(1n)));\nif (renamed(2n) !== 2n) throw new Error(String(renamed(2n)));\nif (busSend(3n) !== 3n) throw new Error(String(busSend(3n)));\n",
    );
}

#[test]
fn a_reexported_constructor_stays_bound_for_a_private_word() {
    let temp = Temp::new("ctor-bind");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Part": { "ply": "./dist/Data/Part.d.ply", "import": "./dist/Data/Part.js" },
    "./Part": { "ply": "./dist/Part.d.ply", "import": "./dist/Part.js" }
"#,
        ),
    );
    temp.write("src/Data/Part.ply", "..data Leaf | Leaf ;\n");
    temp.write(
        "src/Part.ply",
        "..use \"Data/Part\" Leaf ;\n\n.def noted ( -- Leaf ) Leaf ;\n\n..def read ( -- Leaf ) noted ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/Part.js")).unwrap();
    assert!(
        js.contains("import { Leaf } from \"./Data/Part.js\";"),
        "{js}"
    );
    assert!(!js.contains("export { Leaf } from"), "{js}");
    node(
        &temp.0,
        "import { read } from \"./dist/Part.js\";\nif (read().$$tag !== \"Leaf\") throw new Error(String(read().$$tag));\n",
    );
}

#[test]
fn a_private_instance_does_not_break_an_importer() {
    let temp = Temp::new("private-instance");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Lib.ply",
        ".class Hold a .hold ( a -- a ) ;\n\n.data Panel | Panel ;\n\n.def held ( Panel -- Panel ) dup drop ;\n\n.impl Hold Panel .hold held ;\n\n..def answer ( -- Num ) 1 ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Lib\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let iface = fs::read_to_string(temp.0.join("dist/Lib.d.ply")).unwrap();
    assert!(!iface.contains("Panel"), "{iface}");
    assert!(!iface.contains("held"), "{iface}");
}

#[test]
fn a_dependency_interface_installs_superclasses_first() {
    let temp = Temp::new("super");
    temp.write(
        "node_modules/@algosail/cls/package.json",
        r#"{
  "name": "@algosail/cls",
  "type": "module",
  "ply": { "source": "src", "foreign": "foreign", "out": "dist", "language": 3 },
  "exports": {
    "./Mappable": { "ply": "./dist/Mappable.d.ply", "import": "./dist/Mappable.js" },
    "./Applicable": { "ply": "./dist/Applicable.d.ply", "import": "./dist/Applicable.js" },
    "./Wrappable": { "ply": "./dist/Wrappable.d.ply", "import": "./dist/Wrappable.js" }
  }
}"#,
    );
    temp.write(
        "node_modules/@algosail/cls/dist/Mappable.d.ply",
        ".language 3 ;\n\n..class Mappable f .map ( a b. (f a) (a -- b) -- (f b) ) ;\n",
    );
    temp.write(
        "node_modules/@algosail/cls/dist/Applicable.d.ply",
        ".language 3 ;\n\n.use \"Mappable\" Mappable ;\n\n..class Mappable f => Applicable f .apply ( a b. (f a) (f (a -- b)) -- (f b) ) ;\n",
    );
    temp.write(
        "node_modules/@algosail/cls/dist/Wrappable.d.ply",
        ".language 3 ;\n\n.use \"Applicable\" Applicable ;\n\n..class Applicable f => Wrappable f .wrap ( a -- (f a) ) ;\n",
    );
    temp.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    temp.write(
        "src/App.ply",
        ".use \"@algosail/cls/Wrappable\" Wrappable wrap ;\n\n..def use ( f a. Wrappable f => a -- (f a) ) wrap ;\n",
    );
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
}

#[test]
fn local_import_is_checked_and_called() {
    let temp = Temp::new("local");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Data/Num.ply",
        "'' Add two integers.\n..def add ( (Int) (Int) -- Int ) iadd ;\n\n.foreign iadd ( Int Int -- Int ) ;\n\n'' secret\n.def hidden ( Int -- Int ) dup drop ;\n",
    );
    temp.write(
        "foreign/Data/Num.js",
        "export function iadd(a, b) { return a + b; }\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Data/Num\" add ;\n\n..def twice ( Int -- Int ) dup add ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        js.contains("import { add } from \"./Data/Num.js\";"),
        "{js}"
    );
    let num = fs::read_to_string(temp.0.join("dist/Data/Num.js")).unwrap();
    assert!(num.contains("from \"../../foreign/Data/Num.js\""), "{num}");
    let iface = fs::read_to_string(temp.0.join("dist/Data/Num.d.ply")).unwrap();
    assert!(!iface.contains("hidden"), "{iface}");
    assert!(!iface.contains("'' secret\n"), "{iface}");
    assert!(!num.contains("export function hidden"), "{num}");
    assert!(num.contains("function hidden"), "{num}");
    assert!(iface.contains("'' Add two integers.\n"), "{iface}");
    assert!(iface.contains("..def add ( Int Int -- Int ) ;"), "{iface}");
    let module = crate::parse(&iface, crate::ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Data/Num.d.ply", &iface)));
    let crate::ast::Item::Def(def) = &module.items[0] else {
        panic!("expected a definition, got {iface}");
    };
    assert!(def.body.is_empty());
    assert_eq!(def.doc, "Add two integers.");
    assert!(
        matches!(
            def.scheme.effect.input.items.as_slice(),
            [crate::ast::Type::Ctor(left), crate::ast::Type::Ctor(right)]
                if left == "Int" && right == "Int"
        ),
        "{iface}"
    );
    node(
        &temp.0,
        "import { twice } from \"./dist/App.js\";\nif (twice(21n) !== 42n) throw new Error(String(twice(21n)));\n",
    );
}

#[test]
fn build_reports_cycles_exports_names_and_arity() {
    let cycle = Temp::new("cycle");
    cycle.write(
        "package.json",
        &package_json(
            r#"
    "./Data/A": { "ply": "./dist/Data/A.d.ply", "import": "./dist/Data/A.js" },
    "./Data/B": { "ply": "./dist/Data/B.d.ply", "import": "./dist/Data/B.js" }
"#,
        ),
    );
    cycle.write(
        "src/Data/A.ply",
        ".use \"Data/B\" b ;\n\n..def a ( Int -- Int ) b ;\n",
    );
    cycle.write(
        "src/Data/B.ply",
        ".use \"Data/A\" a ;\n\n..def b ( Int -- Int ) a ;\n",
    );
    let error = build(&cycle.0).unwrap_err();
    assert_eq!(error.message, "import cycle: Data.A, Data.B, Data.A");

    let missing = Temp::new("export");
    missing.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    missing.write(
        "src/Data/Num.ply",
        "..def add ( (Int) (Int) -- Int ) drop ;\n",
    );
    missing.write(
        "src/App.ply",
        ".use \"Data/Num\" add ;\n\n..def twice ( Int -- Int ) dup add ;\n",
    );
    let before = fs::read_to_string(missing.0.join("package.json")).unwrap();
    build(&missing.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(missing.0.join("package.json")).unwrap(),
        before
    );
    assert!(missing.0.join("dist/Data/Num.js").is_file());
    assert!(missing.0.join("dist/App.js").is_file());

    let renamed = Temp::new("name");
    renamed.write("package.json", &package_json(""));
    renamed.write(
        "src/data/Num.ply",
        "..def add ( Int -- Int ) dup drop ;\n",
    );
    let error = build(&renamed.0).unwrap_err();
    assert_eq!(
        error.message,
        "module segment 'data' must start with an uppercase letter"
    );

    let arity = Temp::new("arity");
    arity.write(
        "package.json",
        &package_json(
            r#""./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" }"#,
        ),
    );
    arity.write(
        "src/Data/Num.ply",
        "..foreign add ( (Int) (Int) -- Int ) ;\n",
    );
    arity.write(
        "foreign/Data/Num.js",
        "export function add(a) { return a; }\n",
    );
    let error = build(&arity.0).unwrap_err();
    assert_eq!(
        error.message,
        "foreign word add expects 2 parameters, found 1"
    );

    let omitted = Temp::new("no-foreign-dir");
    omitted.write(
        "package.json",
        r#"{ "ply": { "source": "src", "out": "dist", "language": 3 }, "exports": { "./Data/Num": { "ply": "./dist/Data/Num.d.ply" } } }"#,
    );
    omitted.write(
        "src/Data/Num.ply",
        "..foreign add ( Int Int -- Int ) ;\n",
    );
    let error = build(&omitted.0).unwrap_err();
    assert_eq!(error.message, "package.json has no \"ply.foreign\" field");

    let same = Temp::new("foreign-is-source");
    same.write(
        "package.json",
        r#"{ "ply": { "source": "src", "foreign": "src", "out": "dist", "language": 3 } }"#,
    );
    let error = build(&same.0).unwrap_err();
    assert_eq!(
        error.message,
        "ply.foreign must be a different directory from ply.source and ply.out"
    );

    let newer = Temp::new("lang");
    newer.write(
        "package.json",
        r#"{ "ply": { "source": "src", "out": "dist", "language": 4 } }"#,
    );
    let error = build(&newer.0).unwrap_err();
    assert_eq!(
        error.message,
        "language version 4 is newer than this compiler (3)"
    );
}

#[test]
fn type_pattern_and_check_imports_are_not_cycles() {
    let types = Temp::new("type-cycle");
    types.write(
        "package.json",
        &package_json(
            r#"
    "./Data/A": { "ply": "./dist/Data/A.d.ply", "import": "./dist/Data/A.js" },
    "./Data/B": { "ply": "./dist/Data/B.d.ply", "import": "./dist/Data/B.js" }
"#,
        ),
    );
    types.write(
        "src/Data/A.ply",
        ".use \"Data/B\" B ;\n\n..data A | A ;\n\n.def idA ( B -- B ) dup drop ;\n",
    );
    types.write(
        "src/Data/B.ply",
        ".use \"Data/A\" A ;\n\n..data B | B ;\n\n.def idB ( A -- A ) dup drop ;\n",
    );
    build(&types.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let a_js = fs::read_to_string(types.0.join("dist/Data/A.js")).unwrap();
    assert!(!a_js.contains("Data/B.js"), "{a_js}");

    let patterns = Temp::new("pattern-cycle");
    patterns.write(
        "package.json",
        &package_json(
            r#"
    "./Data/PatA": { "ply": "./dist/Data/PatA.d.ply", "import": "./dist/Data/PatA.js" },
    "./Data/PatB": { "ply": "./dist/Data/PatB.d.ply", "import": "./dist/Data/PatB.js" }
"#,
        ),
    );
    patterns.write(
        "src/Data/PatA.ply",
        ".use \"Data/PatB\" Leaf ;\n\n..data Tok | Tok ;\n\n..def use ( Leaf -- Int ) Leaf -> drop 1n ;\n",
    );
    patterns.write(
        "src/Data/PatB.ply",
        ".use \"Data/PatA\" Tok ;\n\n..data Leaf | Leaf ;\n\n..def make ( -- Tok ) Tok ;\n",
    );
    build(&patterns.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let pat_a = fs::read_to_string(patterns.0.join("dist/Data/PatA.js")).unwrap();
    let pat_b = fs::read_to_string(patterns.0.join("dist/Data/PatB.js")).unwrap();
    assert!(!pat_a.contains("PatB.js"), "{pat_a}");
    assert!(pat_b.contains("PatA.js"), "{pat_b}");

    let checks = Temp::new("check-cycle");
    checks.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Pa": { "ply": "./dist/Data/Pa.d.ply", "import": "./dist/Data/Pa.js" },
    "./Data/Pb": { "ply": "./dist/Data/Pb.d.ply", "import": "./dist/Data/Pb.js" }
"#,
        ),
    );
    checks.write(
        "src/Data/Pa.ply",
        ".use \"Data/Pb\" b ;\n\n..def a ( Int -- Int ) dup drop ;\n\n.test \"calls b\" < 1n > 1n b ;\n",
    );
    checks.write(
        "src/Data/Pb.ply",
        ".use \"Data/Pa\" a ;\n\n..def b ( Int -- Int ) dup drop ;\n\n.test \"calls a\" < 1n > 1n a ;\n",
    );
    check_package(&checks.0).unwrap_or_else(|error| panic!("{}", error.render()));
    build(&checks.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let homes = Temp::new("method-home-cycle");
    homes.write(
        "package.json",
        &package_json(
            r#"
    "./Data/HoldA": { "ply": "./dist/Data/HoldA.d.ply", "import": "./dist/Data/HoldA.js" },
    "./Data/HoldB": { "ply": "./dist/Data/HoldB.d.ply", "import": "./dist/Data/HoldB.js" }
"#,
        ),
    );
    homes.write(
        "src/Data/HoldA.ply",
        ".use \"Data/HoldB\" B ;\n\n..class Hold a .hold ( a -- Int ) ;\n\n.impl Hold A .hold fromA ;\n\n..data A | A ;\n\n..def fromA ( A -- Int ) drop 1n ;\n\n..def useA ( B -- Int ) hold ;\n",
    );
    homes.write(
        "src/Data/HoldB.ply",
        ".use \"Data/HoldA\" A hold ;\n\n.impl Hold B .hold fromB ;\n\n..data B | B ;\n\n..def fromB ( B -- Int ) drop 2n ;\n\n..def useB ( A -- Int ) hold ;\n",
    );
    let error = build(&homes.0).unwrap_err();
    assert_eq!(
        error.message,
        "import cycle: Data.HoldA, Data.HoldB, Data.HoldA"
    );
}

#[test]
fn class_dictionary_imports_the_implementing_word() {
    let eq = ".foreign ieq ( Int Int -- Bool ) ;\n\n..class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) ieq ;\n\n.impl Eq Int .eq eqInt ;\n\n..def same ( a. Eq a => a a -- Bool ) eq ;\n";
    let eq_js = "export function ieq(a, b) { return a === b; }\n";
    let exports = r#"
    "./Data/Eq": { "ply": "./dist/Data/Eq.d.ply", "import": "./dist/Data/Eq.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#;
    let temp = Temp::new("class");
    temp.write("package.json", &package_json(exports));
    temp.write("src/Data/Eq.ply", eq);
    temp.write("foreign/Data/Eq.js", eq_js);
    temp.write(
        "src/App.ply",
        ".use \"Data/Eq\" same ;\n\n..def use ( Int Int -- Bool ) same ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let iface = fs::read_to_string(temp.0.join("dist/Data/Eq.d.ply")).unwrap();
    assert!(
        iface.contains("..class Eq a\n  .eq ( a a -- Bool )\n;"),
        "{iface}"
    );
    assert!(iface.contains(".impl Eq Int\n  .eq eqInt\n;"), "{iface}");
    assert!(!iface.contains(".def eq ( Eq a =>"), "{iface}");
    let js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        js.contains("import { same, eqInt } from \"./Data/Eq.js\";"),
        "{js}"
    );
    assert!(js.contains("eq: eqInt"), "{js}");
    node(
        &temp.0,
        "import { use } from \"./dist/App.js\";\nif (use(1n, 1n) !== true) throw new Error(\"eq\");\nif (use(1n, 2n) !== false) throw new Error(\"neq\");\n",
    );

    let via = Temp::new("class-via");
    via.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Eq": { "ply": "./dist/Data/Eq.d.ply", "import": "./dist/Data/Eq.js" },
    "./Data/Cmp": { "ply": "./dist/Data/Cmp.d.ply", "import": "./dist/Data/Cmp.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    via.write(
        "src/Data/Eq.ply",
        ".foreign ieq ( Int Int -- Bool ) ;\n\n..class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) ieq ;\n\n.impl Eq Int .eq eqInt ;\n",
    );
    via.write("foreign/Data/Eq.js", eq_js);
    via.write(
        "src/Data/Cmp.ply",
        ".use \"Data/Eq\" Eq eq ;\n\n..def same ( a. Eq a => a a -- Bool ) eq ;\n",
    );
    via.write(
        "src/App.ply",
        ".use \"Data/Cmp\" same ;\n\n..def use ( Int Int -- Bool ) same ;\n",
    );
    build(&via.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(via.0.join("dist/App.js")).unwrap();
    assert!(
        js.contains("import { same } from \"./Data/Cmp.js\";"),
        "{js}"
    );
    assert!(
        js.contains("import { eqInt } from \"./Data/Eq.js\";"),
        "{js}"
    );
    node(
        &via.0,
        "import { use } from \"./dist/App.js\";\nif (use(1n, 1n) !== true) throw new Error(\"via\");\n",
    );
    via.write(
        "src/App.ply",
        ".use \"Data/Cmp\" same ;\n.use \"Data/Eq\" ;\n\n..def use ( Int Int -- Bool ) same ;\n",
    );
    build(&via.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let bare = Temp::new("class-bare");
    bare.write("package.json", &package_json(exports));
    bare.write(
        "src/Data/Eq.ply",
        ".foreign ieq ( Int Int -- Bool ) ;\n\n.class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) ieq ;\n\n.impl Eq Int .eq eqInt ;\n",
    );
    bare.write("foreign/Data/Eq.js", eq_js);
    bare.write(
        "src/App.ply",
        ".use \"Data/Eq\" * ;\n\n..def use ( Int Int -- Bool ) eq ;\n",
    );
    let error = build(&bare.0).unwrap_err();
    assert_eq!(error.message, "undefined word eq");

    let own = Temp::new("builtin-head");
    own.write("package.json", &package_json(exports));
    own.write(
        "src/Data/Eq.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n",
    );
    own.write(
        "src/App.ply",
        ".use \"Data/Eq\" Eq ;\n\n.def eqBool ( Bool Bool -- Bool ) drop drop true ;\n\n.impl Eq Bool .eq eqBool ;\n",
    );
    build(&own.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let orphan = Temp::new("orphan");
    orphan.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Eq": { "ply": "./dist/Data/Eq.d.ply", "import": "./dist/Data/Eq.js" },
    "./Data/Maybe": { "ply": "./dist/Data/Maybe.d.ply", "import": "./dist/Data/Maybe.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    orphan.write(
        "src/Data/Eq.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n",
    );
    orphan.write(
        "src/Data/Maybe.ply",
        "..data Maybe a | Nothing | Just a ;\n",
    );
    orphan.write(
        "src/App.ply",
        ".use \"Data/Eq\" Eq ;\n.use \"Data/Maybe\" Maybe ;\n\n.def eqMaybe ( a. (Maybe a) (Maybe a) -- Bool ) drop drop true ;\n\n.impl Eq (Maybe a) .eq eqMaybe ;\n",
    );
    let error = build(&orphan.0).unwrap_err();
    assert_eq!(error.message, "orphan instance Eq (Maybe a)");

    let local = Temp::new("local-head");
    local.write("package.json", &package_json(exports));
    local.write(
        "src/Data/Eq.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n",
    );
    local.write(
        "src/App.ply",
        ".use \"Data/Eq\" Eq eq ;\n\n.data Box a | Mk a ;\n\n.def eqBox ( a. (Box a) (Box a) -- Bool ) drop drop true ;\n\n.impl Eq (Box a) .eq eqBox ;\n\n.def use ( (Box Int) (Box Int) -- Bool ) eq ;\n",
    );
    build(&local.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!local.0.join("dist/App.js").is_file());
    let js = super::javascript_file(&local.0.join("src/App.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(js.contains("eqBox("), "{js}");

    let both = Temp::new("two-classes-one-method");
    both.write(
        "package.json",
        &package_json(
            r#"
    "./Data/Eq": { "ply": "./dist/Data/Eq.d.ply", "import": "./dist/Data/Eq.js" },
    "./Data/Also": { "ply": "./dist/Data/Also.d.ply", "import": "./dist/Data/Also.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    both.write(
        "src/Data/Eq.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n",
    );
    both.write(
        "src/Data/Also.ply",
        "..class Also a .eq ( a a -- Bool ) ;\n",
    );
    both.write(
        "src/App.ply",
        ".use \"Data/Eq\" Eq ;\n.use \"Data/Also\" Also ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq, Also Int .eq eqInt ;\n",
    );
    let error = build(&both.0).unwrap_err();
    assert_eq!(error.message, "method eq is a method of Eq and Also");
}

#[test]
fn zero_arg_foreign_keeps_its_js_arity() {
    let temp = Temp::new("io");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Io": { "ply": "./dist/Data/Io.d.ply", "import": "./dist/Data/Io.js" }"#,
        ),
    );
    temp.write(
        "src/Data/Io.ply",
        "..foreign read ( -- Str ) ;\n\n..def line ( -- Str ) read ;\n",
    );
    temp.write(
        "foreign/Data/Io.js",
        "export function read() { return \"hi\"; }\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/Data/Io.js")).unwrap();
    assert!(js.contains("from \"../../foreign/Data/Io.js\""), "{js}");
    assert!(js.contains("read()"), "{js}");
    assert!(!js.contains("read(v"), "{js}");
    let iface = fs::read_to_string(temp.0.join("dist/Data/Io.d.ply")).unwrap();
    assert!(iface.contains("..foreign read ( -- Str ) ;"), "{iface}");
    assert!(iface.contains("..def line ( -- Str ) ;"), "{iface}");
    node(
        &temp.0,
        "import { line } from \"./dist/Data/Io.js\";\nif (line() !== \"hi\") throw new Error(\"io\");\n",
    );

    temp.write(
        "src/Data/Io.ply",
        "..foreign read ( -- Str ) ;\n\n..def line ( -- Int ) read ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.message, "type mismatch: expected Int, found Str");
}

#[test]
fn private_foreign_is_called_and_not_exported() {
    let temp = Temp::new("priv-foreign");
    temp.write(
        "package.json",
        &package_json(
            r#""./Data/Io": { "ply": "./dist/Data/Io.d.ply", "import": "./dist/Data/Io.js" }"#,
        ),
    );
    temp.write(
        "src/Data/Io.ply",
        "..foreign read ( -- Str ) ;\n\n.foreign secret ( -- Str ) ;\n\n..def useSecret ( -- Str ) secret ;\n\n.def hidden ( Str -- Str ) drop secret ;\n",
    );
    temp.write(
        "foreign/Data/Io.js",
        "export function read() { return \"hi\"; }\nexport function secret() { return \"sh\"; }\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/Data/Io.js")).unwrap();
    assert!(
        js.contains("import { read, secret } from \"../../foreign/Data/Io.js\";"),
        "{js}"
    );
    assert!(js.contains("export { read };"), "{js}");
    let export_line = js
        .lines()
        .find(|line| line.starts_with("export {"))
        .unwrap();
    assert_eq!(export_line, "export { read };");
    assert!(js.contains("function hidden"), "{js}");
    assert!(!js.contains("export function hidden"), "{js}");
    assert!(js.contains("export function useSecret"), "{js}");
    let iface = fs::read_to_string(temp.0.join("dist/Data/Io.d.ply")).unwrap();
    assert!(iface.contains("..foreign read ( -- Str ) ;"), "{iface}");
    assert!(iface.contains("..def useSecret ( -- Str ) ;"), "{iface}");
    assert!(!iface.contains("secret"), "{iface}");
    assert!(!iface.contains("hidden"), "{iface}");
    crate::parse(&iface, crate::ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Data/Io.d.ply", &iface)));
    node(
        &temp.0,
        "import { useSecret, read } from \"./dist/Data/Io.js\";\nif (read() !== \"hi\" || useSecret() !== \"sh\") throw new Error(\"io\");\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Data/Io\" secret ;\n\n..def use ( -- Str ) secret ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.message, ".use \"Data/Io\" does not export secret");
}

#[test]
fn main_runs_from_node_and_an_import_does_not_call_it() {
    let temp = Temp::new("entry-main");
    temp.write("package.json", &package_json(""));
    temp.write(
        "src/App.ply",
        ".foreign touch ( -- Unit ) ;\n\n.run touch drop ;\n",
    );
    temp.write(
        "src/Tool.ply",
        ".foreign touch ( -- Unit ) ;\n\n..def main ( -- Unit ) touch ;\n",
    );
    temp.write("src/Other.ply", ".def idle ( -- Unit ) unit ;\n");
    let app_mark = temp.0.join("app.txt");
    let tool_mark = temp.0.join("tool.txt");
    temp.write("foreign/App.js", &touch_js(&app_mark));
    temp.write("foreign/Tool.js", &touch_js(&tool_mark));
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist").exists());
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(app.contains("function ply$init("), "{app}");
    assert!(app.contains("ply$init();"), "{app}");
    assert!(!app.contains("plyIsEntry"), "{app}");
    assert!(!app.contains("import.meta"), "{app}");
    assert!(!app.contains("node:fs"), "{app}");
    assert!(!app.contains("node:url"), "{app}");
    let tool = fs::read_to_string(temp.0.join("dist/Tool.js")).unwrap();
    assert!(tool.contains("export function main("), "{tool}");
    assert!(!tool.contains("plyIsEntry"), "{tool}");
    assert!(!tool.contains("ply$init"), "{tool}");
    assert!(!temp.0.join("dist/Other.js").is_file());
    assert!(!temp.0.join("dist/Other.d.ply").is_file());
    assert!(!temp.0.join("dist/run.js").exists());
    assert!(!temp.0.join("dist/script.js").exists());

    // A regular exported word named `main` is not auto-called on import or direct Node execution.
    let importer = temp.0.join("use.mjs");
    fs::write(
        &importer,
        "import { main } from \"./dist/Tool.js\";\nif (typeof main !== \"function\") throw new Error(\"main\");\n",
    )
    .unwrap();
    let imported = Command::new("node")
        .arg(&importer)
        .current_dir(&temp.0)
        .output()
        .unwrap();
    assert!(
        imported.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&imported.stderr)
    );
    assert!(!tool_mark.exists(), "import called main");

    let tool_run = Command::new("node")
        .arg(temp.0.join("dist/Tool.js"))
        .output()
        .unwrap();
    assert!(
        tool_run.status.success(),
        "{}",
        String::from_utf8_lossy(&tool_run.stderr)
    );
    assert!(!tool_mark.exists(), "running Tool.js auto-called main");

    // Top-level executable code in App.ply runs when Node executes dist/App.js.
    let app_run = Command::new("node")
        .arg(temp.0.join("dist/App.js"))
        .output()
        .unwrap();
    assert!(
        app_run.status.success(),
        "{}",
        String::from_utf8_lossy(&app_run.stderr)
    );
    assert_eq!(fs::read_to_string(&app_mark).unwrap(), "ran\n");
    assert!(!tool_mark.exists());

    // Top-level code that throws exits with status 1.
    temp.write(
        "src/Tool.ply",
        ".foreign boom ( -- Unit ) ;\n\n.run boom drop ;\n",
    );
    temp.write(
        "foreign/Tool.js",
        "export function boom() { throw new Error(\"boom\"); }\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let thrown = Command::new("node")
        .arg(temp.0.join("dist/Tool.js"))
        .output()
        .unwrap();
    assert_eq!(thrown.status.code(), Some(1));
}

#[test]
fn main_accepts_only_the_unit_scheme() {
    let temp = Temp::new("entry-scheme");
    temp.write(
        "package.json",
        "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"App\" }\n}\n",
    );
    // `main` is an ordinary word with no special scheme restriction (PL0115 removed).
    temp.write("src/App.ply", ".def main ( . -- . Unit ) unit ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    temp.write("src/App.ply", ".def main ( -- Num ) 1 ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    temp.write(
        "src/App.ply",
        ".def main ( a. a -- a Unit ) unit ;\n",
    );
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    // Without top-level executable code, `compile` rejects the entry module with PL0129.
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0129", "{}", error.render());

    // Non-entry modules with only definitions emit neither `.js` nor `.d.ply`.
    temp.write("src/Idle.ply", ".def start ( -- Unit ) unit ;\n");
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist/Idle.js").is_file());
    assert!(!temp.0.join("dist/Idle.d.ply").is_file());

    // Top-level code must leave an empty stack; leaving a value on the stack fails typecheck.
    temp.write("src/App.ply", ".run 1 ;\n");
    let error = check_package(&temp.0).unwrap_err();
    assert!(!error.code.is_empty(), "{}", error.render());

    // Top-level code that starts and ends with an empty stack checks and compiles.
    temp.write("src/App.ply", ".run unit drop ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    compile(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));

    // A lone snippet with `main` does not emit `plyIsEntry`; top-level code emits `ply$init();`.
    let lone = Temp::new("entry-snippet");
    lone.write("App.ply", ".def main ( -- Num ) 1 ;\n");
    let js = super::javascript_file(&lone.0.join("App.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(js.contains("function main("), "{js}");
    assert!(!js.contains("plyIsEntry"), "{js}");
    assert!(!js.contains("ply$init"), "{js}");
    lone.write("App.ply", ".run unit drop ;\n");
    let js = super::javascript_file(&lone.0.join("App.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(js.contains("ply$init();"), "{js}");
    assert!(!js.contains("plyIsEntry"), "{js}");
}

#[test]
fn public_import_publishes_the_word_and_the_instance() {
    let lib = "\
'' Two numbers.
..class Eq a .eq ( a a -- Bool ) ;

..data Box a | Box a ;

'' Equal numbers.
.def eqNum ( Num Num -- Bool ) drop drop true ;

.def eqBox ( a. (Box a) (Box a) -- Bool ) drop drop true ;

.impl Eq Num .eq eqNum ;

.impl Eq (Box a) .eq eqBox ;

'' A number.
..def answer ( -- Num ) 1 ;

.def hidden ( -- Num ) 0 ;
";
    let exports = r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./Wide": { "ply": "./dist/Wide.d.ply", "import": "./dist/Wide.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" },
    "./UseAll": { "ply": "./dist/UseAll.d.ply", "import": "./dist/UseAll.js" }
"#;
    let temp = Temp::new("public");
    temp.write("package.json", &package_json(exports));
    temp.write("src/Lib.ply", lib);
    temp.write("src/Door.ply", "..use \"Lib\" answer ;\n");
    temp.write("src/Wide.ply", "..use \"Lib\" answer ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Door\" answer ;\n.use \"Lib\" Eq eq ;\n\n..def same ( a. Eq a => a a -- Bool ) eq ;\n\n..def use ( Num Num -- Bool ) same ;\n",
    );
    temp.write(
        "src/UseAll.ply",
        ".use \"Door\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let door = fs::read_to_string(temp.0.join("dist/Door.js")).unwrap();
    assert!(
        door.contains("export { answer } from \"./Lib.js\";"),
        "{door}"
    );
    assert!(!door.contains("eqNum"), "{door}");
    assert!(!door.contains("eqBox"), "{door}");
    assert!(!door.contains("function "), "{door}");
    let door_iface = fs::read_to_string(temp.0.join("dist/Door.d.ply")).unwrap();
    assert!(
        door_iface.contains("..use \"Lib\" answer ;\n"),
        "{door_iface}"
    );
    assert!(!door_iface.contains("~ public"), "{door_iface}");
    assert!(!door_iface.contains(".impl Eq "), "{door_iface}");
    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(!app.contains("answer"), "{app}");
    assert!(app.contains("import { eqNum } from \"./Lib.js\";"), "{app}");
    assert!(app.contains("eq: eqNum"), "{app}");
    let wide = fs::read_to_string(temp.0.join("dist/UseAll.js")).unwrap();
    assert!(
        wide.contains("answer") && wide.contains("from \"./Door.js\""),
        "{wide}"
    );
    assert!(!wide.contains("eqNum"), "{wide}");
    node(
        &temp.0,
        "import { use } from \"./dist/App.js\";\nif (use(1, 2) !== true) throw new Error(\"eq\");\n",
    );

    let again = Temp::new("public-again");
    again.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    again.write("src/Lib.ply", lib);
    again.write("src/Door.ply", "..use \"Lib\" answer ;\n");
    again.write(
        "src/App.ply",
        ".use \"Door\" ;\n.use \"Lib\" ;\n.use \"Lib\" Eq eq ;\n\n..def use ( Num Num -- Bool ) eq ;\n",
    );
    build(&again.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let hidden = Temp::new("public-hidden");
    hidden.write(
        "package.json",
        &package_json(r#""./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" }, "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" }"#),
    );
    hidden.write("src/Lib.ply", lib);
    hidden.write("src/Door.ply", "..use \"Lib\" hidden ;\n");
    let error = build(&hidden.0).unwrap_err();
    assert_eq!(error.message, ".use \"Lib\" does not export hidden");

    let dup = Temp::new("public-dup");
    dup.write(
        "package.json",
        &package_json(r#""./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" }, "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" }"#),
    );
    dup.write("src/Lib.ply", lib);
    dup.write(
        "src/Door.ply",
        "..use \"Lib\" answer ;\n\n..def answer ( -- Num ) 2 ;\n",
    );
    let error = build(&dup.0).unwrap_err();
    assert_eq!(error.message, "duplicate definition answer");

    let clash = Temp::new("public-clash");
    clash.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    clash.write("src/Lib.ply", lib);
    clash.write("src/Door.ply", "..use \"Lib\" Eq ;\n");
    clash.write(
        "src/App.ply",
        ".use \"Door\" Eq ;\n\n.def eqNum ( Num Num -- Bool ) drop drop false ;\n\n.impl Eq Num .eq eqNum ;\n",
    );
    let error = build(&clash.0).unwrap_err();
    assert_eq!(error.message, "incoherent instance Eq Num");

    let stopped = Temp::new("public-stopped");
    stopped.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./Mid": { "ply": "./dist/Mid.d.ply", "import": "./dist/Mid.js" },
    "./Next": { "ply": "./dist/Next.d.ply", "import": "./dist/Next.js" }
"#,
        ),
    );
    stopped.write("src/Lib.ply", lib);
    stopped.write("src/Door.ply", "..use \"Lib\" answer ;\n");
    stopped.write(
        "src/Mid.ply",
        ".use \"Door\" answer ;\n.use \"Lib\" Eq eq ;\n\n..def pass ( Num Num -- Bool ) eq ;\n\n..def same ( a. Eq a => a a -- Bool ) eq ;\n",
    );
    stopped.write(
        "src/Next.ply",
        ".use \"Mid\" same ;\n\n..def use ( Num Num -- Bool ) same ;\n",
    );
    build(&stopped.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let next = fs::read_to_string(stopped.0.join("dist/Next.js")).unwrap();
    assert!(
        next.contains("eqNum") && next.contains("from \"./Lib.js\""),
        "{next}"
    );

    let both = Temp::new("public-both");
    both.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    both.write("src/Lib.ply", lib);
    both.write("src/Door.ply", "..use \"Lib\" Box ;\n");
    both.write(
        "src/App.ply",
        ".use \"Door\" Box ;\n.use \"Lib\" Box ;\n\n..def id ( a. (Box a) -- (Box a) ) dup drop ;\n",
    );
    let error = build(&both.0).unwrap_err();
    assert_eq!(error.message, "duplicate definition Box");
}

#[test]
fn a_published_local_import_resolves_beside_exports() {
    let temp = Temp::new("sibling");
    temp.write(
        "node_modules/@algosail/door/package.json",
        r#"{
  "name": "@algosail/door",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" }
  }
}"#,
    );
    temp.write(
        "node_modules/@algosail/door/dist/Door.d.ply",
        ".language 3 ;\n\n..use \"Lib\" answer ;\n",
    );
    temp.write(
        "node_modules/@algosail/door/dist/Lib.d.ply",
        ".language 3 ;\n\n..def answer ( -- Num ) ;\n",
    );
    temp.write(
        "node_modules/@algosail/door/dist/Lib.js",
        "export function answer() { return 1; }\n",
    );
    temp.write(
        "node_modules/@algosail/door/dist/Door.js",
        "export { answer } from \"./Lib.js\";\n",
    );
    temp.write(
        "package.json",
        &package_json(r#""./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }"#),
    );
    temp.write(
        "src/App.ply",
        ".use \"@algosail/door\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        js.contains("import { answer } from \"@algosail/door\";"),
        "{js}"
    );
    node(
        &temp.0,
        "import { use } from \"./dist/App.js\";\nif (use() !== 1) throw new Error(String(use()));\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"@algosail/door/Lib\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.message, "cannot resolve .use \"@algosail/door/Lib\"");
}

#[test]
fn defaults_entry_and_a_kept_export_key() {
    let fresh = Temp::new("defaults");
    fresh.write(
        "package.json",
        "{\n  \"name\": \"fresh\",\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3 }\n}\n",
    );
    fresh.write("src/App.ply", "..foreign add ( Num Num -- Num ) ;\n");
    fresh.write(
        "foreign/App.js",
        "export function add(a, b) { return a + b; }\n",
    );
    build(&fresh.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let js = fs::read_to_string(fresh.0.join("dist/App.js")).unwrap();
    assert!(js.contains("foreign/App.js"), "{js}");
    assert_eq!(
        fs::read_to_string(fresh.0.join("package.json")).unwrap(),
        "{\n  \"name\": \"fresh\",\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3 }\n}\n"
    );

    let bare = Temp::new("no-foreign");
    bare.write("package.json", "{\n  \"ply\": { \"language\": 3 }\n}\n");
    bare.write("src/App.ply", "..foreign add ( Num Num -- Num ) ;\n");
    let error = build(&bare.0).unwrap_err();
    assert_eq!(error.code, "PL0107", "{}", error.message);

    let typed = Temp::new("entry-type");
    typed.write(
        "package.json",
        "{\n  \"ply\": { \"language\": 3, \"entry\": 1 }\n}\n",
    );
    fs::create_dir(typed.0.join("src")).unwrap();
    let error = build(&typed.0).unwrap_err();
    assert_eq!(error.code, "PL0123", "{}", error.message);

    let missing = Temp::new("entry-missing");
    missing.write(
        "package.json",
        "{\n  \"ply\": { \"language\": 3, \"entry\": \"Missing\" }\n}\n",
    );
    missing.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    let error = build(&missing.0).unwrap_err();
    assert_eq!(error.code, "PL0124", "{}", error.message);

    let aligned = Temp::new("entry-align");
    let original = "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"App\" },\n  \"exports\": {\n    \"./keep\": \"./keep.js\",\n    \".\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" },\n    \"./Old\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" }\n  }\n}\n";
    aligned.write("package.json", original);
    aligned.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    build(&aligned.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(aligned.0.join("package.json")).unwrap(),
        original
    );
    build_exports(&aligned.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(aligned.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    let exports = value.get("exports").unwrap();
    assert_eq!(
        exports.get("./keep").and_then(|item| item.as_str()),
        Some("./keep.js")
    );
    assert_eq!(
        exports
            .get(".")
            .and_then(|item| item.get("ply"))
            .and_then(|item| item.as_str()),
        Some("./dist/Old.d.ply"),
        "{written}"
    );
    assert!(exports.get("./App").is_none(), "{written}");
    assert!(exports.get("./Old").is_none(), "{written}");

    let root = Temp::new("keep-dot");
    root.write(
        "package.json",
        "{\n  \"ply\": { \"language\": 3 },\n  \"exports\": {\n    \".\": { \"ply\": \"./dist/Stream.d.ply\", \"import\": \"./dist/Stream.js\" },\n    \"./Old\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" }\n  }\n}\n",
    );
    root.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    build_exports(&root.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(root.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    let exports = value.get("exports").unwrap();
    assert_eq!(
        exports
            .get(".")
            .and_then(|item| item.get("ply"))
            .and_then(|item| item.as_str()),
        Some("./dist/Stream.d.ply"),
        "{written}"
    );
    assert!(exports.get("./App").is_none(), "{written}");
    assert!(exports.get("./Old").is_none(), "{written}");
}

#[test]
fn source_cannot_use_a_dev_dependency_and_a_check_runs_in_the_source_file() {
    let temp = Temp::new("helpers");
    temp.write(
        "package.json",
        "{\n  \"name\": \"app\",\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3 },\n  \"devDependencies\": { \"@demo/onlydev\": \"1.0.0\" }\n}\n",
    );
    temp.write(
        "node_modules/@demo/onlydev/package.json",
        "{\n  \"name\": \"@demo/onlydev\",\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3 },\n  \"exports\": {\n    \".\": { \"ply\": \"./dist/Door.d.ply\", \"import\": \"./dist/Door.js\" }\n  }\n}\n",
    );
    temp.write(
        "node_modules/@demo/onlydev/dist/Door.d.ply",
        ".language 3 ;\n\n..def answer ( -- Num ) ;\n",
    );
    temp.write(
        "node_modules/@demo/onlydev/dist/Door.js",
        "export function answer() { return 1; }\n",
    );
    temp.write(
        "src/Lib.ply",
        "\
..def answer ( -- Num ) 1 ;

.test \"kept\" < 1 > answer ;
",
    );
    temp.write(
        "src/Bad.ply",
        ".use \"@demo/onlydev\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    let error = build(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0121", "{}", error.message);
    assert_eq!(error.message, "~ \"@demo/onlydev\" is a devDependency");
    fs::remove_file(temp.0.join("src/Bad.ply")).unwrap();

    let blocked = ".use \"Support/Session\" twice ;\n\n..def use ( -- Num ) twice ;\n";
    let error = check_buffer(&temp.0.join("src/Lib.ply"), blocked).unwrap_err();
    assert_eq!(error.message, "cannot resolve .use \"Support/Session\"");

    let report = crate::test_run::test_package(&temp.0, "**/*.ply")
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!report.failed(), "{report:?}");
    assert_eq!(report.files.len(), 1);
    assert_eq!(report.files[0].checks[0].name, "kept");
    assert!(report.files[0].checks[0].ok);
    let js = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    assert!(!js.contains("ply_check_"), "{js}");
}

#[test]
fn an_unlisted_instance_word_is_still_called() {
    let temp = Temp::new("map-hidden");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Classes/Mappable": { "ply": "./dist/Classes/Mappable.d.ply", "import": "./dist/Classes/Mappable.js" },
    "./Data/Stream": { "ply": "./dist/Data/Stream.d.ply", "import": "./dist/Data/Stream.js" },
    "./Stream": { "ply": "./dist/Stream.d.ply", "import": "./dist/Stream.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Classes/Mappable.ply",
        "..class Mappable f .map ( a b. (f a) (a -- b) -- (f b) ) ;\n",
    );
    temp.write(
        "src/Data/Stream.ply",
        ".use \"Classes/Mappable\" Mappable map ;\n\n..data Stream a | Stream a ;\n\n.def mapStream ( a b. (Stream a) (a -- b) -- (Stream b) ) Stream _ -> [ Stream>> ] dip call Stream ;\n\n.impl Mappable Stream .map mapStream ;\n",
    );
    temp.write("src/Stream.ply", "..use \"Data/Stream\" Stream ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Stream\" Stream ;\n.use \"Classes/Mappable\" map ;\n\n..def twice ( (Stream Num) -- (Stream Num) ) [ dup drop ] map ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let facade = fs::read_to_string(temp.0.join("dist/Stream.js")).unwrap();
    assert!(!facade.contains("mapStream"), "{facade}");
    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        app.contains("import { mapStream } from \"./Data/Stream.js\";"),
        "{app}"
    );
    node(
        &temp.0,
        "import { twice } from \"./dist/App.js\";\nimport { Stream } from \"./dist/Data/Stream.js\";\nconst out = twice(Stream(1));\nif (out.value !== 1) throw new Error(JSON.stringify(out));\n",
    );
}

#[test]
fn an_instance_only_module_is_built() {
    let temp = Temp::new("instance-only");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Eq": { "ply": "./dist/Eq.d.ply" },
    "./Num": { "ply": "./dist/Num.d.ply", "import": "./dist/Num.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Eq.ply",
        "..class Eq a .eq ( a a -- Bool ) ;\n",
    );
    temp.write(
        "src/Num.ply",
        "..def eqStr ( Str Str -- Bool ) drop drop true ;\n",
    );
    temp.write(
        "src/Laws.ply",
        ".use \"Eq\" Eq ;\n\n.def eqInt ( Int Int -- Bool ) drop drop false ;\n\n.impl Eq Int .eq eqInt ;\n",
    );
    temp.write(
        "src/Borrowed.ply",
        ".use \"Eq\" Eq ;\n.use \"Num\" eqStr ;\n\n.impl Eq Str .eq eqStr ;\n",
    );
    temp.write(
        "src/Mixed.ply",
        ".use \"Eq\" Eq ;\n\n.data Box | Box ;\n\n.def eqBox ( Box Box -- Bool ) drop drop true ;\n\n.def eqNum ( Num Num -- Bool ) drop drop false ;\n\n.impl Eq Box .eq eqBox ;\n\n.impl Eq Num .eq eqNum ;\n",
    );
    temp.write(
        "src/Secret.ply",
        ".use \"Eq\" Eq ;\n\n.data Box | Box ;\n\n.def eqBox ( Box Box -- Bool ) drop drop true ;\n\n.impl Eq Box .eq eqBox ;\n",
    );
    temp.write(
        "src/Hidden.ply",
        ".def step ( Int -- Int ) dup drop ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Laws\" ;\n.use \"Borrowed\" ;\n.use \"Mixed\" ;\n.use \"Eq\" eq ;\n\n..def use ( Int Int -- Bool ) eq ;\n\n..def useStr ( Str Str -- Bool ) eq ;\n\n..def useNum ( Num Num -- Bool ) eq ;\n",
    );
    temp.write("dist/Laws.js", "stale\n");
    temp.write("dist/Secret.js", "stale\n");
    temp.write("dist/Hidden.js", "stale\n");
    let original = fs::read_to_string(temp.0.join("package.json")).unwrap();
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );

    let laws = fs::read_to_string(temp.0.join("dist/Laws.js")).unwrap();
    assert!(laws.contains("export function eqInt"), "{laws}");
    assert!(!laws.contains("export { eqInt"), "{laws}");
    let laws_iface = fs::read_to_string(temp.0.join("dist/Laws.d.ply")).unwrap();
    assert!(laws_iface.contains(".impl Eq Int"), "{laws_iface}");
    assert!(laws_iface.contains("eqInt"), "{laws_iface}");
    assert!(!laws_iface.contains("..def eqInt"), "{laws_iface}");

    let borrowed = fs::read_to_string(temp.0.join("dist/Borrowed.js")).unwrap();
    assert!(
        borrowed.contains("export { eqStr } from \"./Num.js\";"),
        "{borrowed}"
    );
    assert!(!borrowed.contains("export function"), "{borrowed}");
    let borrowed_iface = fs::read_to_string(temp.0.join("dist/Borrowed.d.ply")).unwrap();
    assert!(borrowed_iface.contains(".impl Eq Str"), "{borrowed_iface}");

    let mixed = fs::read_to_string(temp.0.join("dist/Mixed.js")).unwrap();
    assert!(mixed.contains("export function eqNum"), "{mixed}");
    assert!(mixed.contains("function eqBox"), "{mixed}");
    assert!(!mixed.contains("export function eqBox"), "{mixed}");
    let mixed_iface = fs::read_to_string(temp.0.join("dist/Mixed.d.ply")).unwrap();
    assert!(mixed_iface.contains(".impl Eq Num"), "{mixed_iface}");
    assert!(!mixed_iface.contains("Box"), "{mixed_iface}");

    assert!(!temp.0.join("dist/Secret.js").is_file());
    assert!(!temp.0.join("dist/Secret.d.ply").is_file());
    assert!(!temp.0.join("dist/Hidden.js").is_file());
    assert!(!temp.0.join("dist/Hidden.d.ply").is_file());

    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(
        app.contains("import { eqInt } from \"./Laws.js\";"),
        "{app}"
    );
    assert!(
        app.contains("import { eqStr } from \"./Borrowed.js\";"),
        "{app}"
    );
    assert!(
        app.contains("import { eqNum } from \"./Mixed.js\";"),
        "{app}"
    );
    node(
        &temp.0,
        "import { use, useStr, useNum } from \"./dist/App.js\";\nif (use(1n, 2n) !== false) throw new Error(\"int\");\nif (useStr(\"a\", \"b\") !== true) throw new Error(\"str\");\nif (useNum(1, 2) !== false) throw new Error(\"num\");\n",
    );

    build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(temp.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    let exports = value.get("exports").unwrap();
    for name in ["./Laws", "./Borrowed", "./Mixed"] {
        let entry = exports
            .get(name)
            .unwrap_or_else(|| panic!("{name} missing in {written}"));
        assert!(entry.get("ply").is_some(), "{name} in {written}");
        assert!(entry.get("import").is_some(), "{name} in {written}");
    }
    for name in ["./Hidden", "./Secret"] {
        assert!(exports.get(name).is_none(), "{name} in {written}");
    }

    let consumer = Temp::new("instance-consumer");
    let link = consumer.0.join("node_modules/@algosail/b");
    fs::create_dir_all(link.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(&temp.0, &link).unwrap();
    consumer.write(
        "package.json",
        "{\n  \"name\": \"@algosail/app\",\n  \"type\": \"module\",\n  \"dependencies\": { \"@algosail/b\": \"0.0.0\" },\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    consumer.write(
        "src/Use.ply",
        ".use \"@algosail/b/Laws\" ;\n.use \"@algosail/b/Borrowed\" ;\n.use \"@algosail/b/Eq\" eq ;\n\n..def use ( Int Int -- Bool ) eq ;\n\n..def useStr ( Str Str -- Bool ) eq ;\n",
    );
    build(&consumer.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let use_js = fs::read_to_string(consumer.0.join("dist/Use.js")).unwrap();
    assert!(
        use_js.contains("import { eqInt } from \"@algosail/b/Laws\";"),
        "{use_js}"
    );
    assert!(
        use_js.contains("import { eqStr } from \"@algosail/b/Borrowed\";"),
        "{use_js}"
    );
    node(
        &consumer.0,
        "import { use, useStr } from \"./dist/Use.js\";\nif (use(1n, 2n) !== false) throw new Error(\"int\");\nif (useStr(\"a\", \"b\") !== true) throw new Error(\"str\");\n",
    );
}

#[test]
fn compile_writes_a_shaken_page_and_keeps_the_node_guard() {
    let lib = Temp::new("page-lib");
    lib.write(
        "package.json",
        r#"{
  "name": "@algosail/lib",
  "type": "module",
  "ply": { "source": "src", "foreign": "foreign", "out": "dist", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" }
  }
}
"#,
    );
    lib.write(
        "src/Lib.ply",
        "..foreign ping ( -- Unit ) ;\n\n.foreign boom ( -- Unit ) ;\n\n.def main ( -- Unit ) boom ;\n",
    );
    let boom_mark = lib.0.join("boom.txt");
    let boom_lit = serde_json::to_string(&boom_mark.to_string_lossy().into_owned()).unwrap();
    lib.write(
        "foreign/Lib.js",
        &format!(
            "import {{\n  inner\n}} from \"./Inner.js\";\n\nexport class Marker {{}}\nlet n = 0;\nexport function ping() {{\n  inner();\n  n += 1;\n  if (!(new Marker() instanceof Marker)) throw new Error(\"class\");\n  if (n !== 1) throw new Error(String(n));\n}}\nexport function boom() {{\n  globalThis.process.getBuiltinModule(\"fs\").appendFileSync({boom_lit}, \"boom\\n\");\n}}\n"
        ),
    );
    lib.write("foreign/Inner.js", "export function inner() {}\n");
    build(&lib.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!lib.0.join("dist/script.js").exists());

    let app = Temp::new("page-app");
    let app_mark = app.0.join("app.txt");
    let app_lit = serde_json::to_string(&app_mark.to_string_lossy().into_owned()).unwrap();
    app.write(
        "package.json",
        r#"{
  "name": "@algosail/app",
  "type": "module",
  "dependencies": { "@algosail/lib": "0.0.0" },
  "ply": { "source": "src", "foreign": "foreign", "out": "dist", "language": 3, "entry": "App" },
  "exports": {}
}
"#,
    );
    app.write("src/Face.ply", "..use \"@algosail/lib\" ping ;\n");
    app.write(
        "src/App.ply",
        ".use \"Face\" ping ;\n\n.foreign touch ( -- Unit ) ;\n\n.def spare ( -- Unit ) touch ;\n\n.run ping drop touch drop ;\n",
    );
    app.write(
        "foreign/App.js",
        &format!(
            "export function touch() {{\n  globalThis.process.getBuiltinModule(\"fs\").appendFileSync({app_lit}, \"ran\\n\");\n}}\n"
        ),
    );
    let link = app.0.join("node_modules/@algosail/lib");
    fs::create_dir_all(link.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(&lib.0, &link).unwrap();

    check_package(&app.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!app.0.join("dist").exists());
    build(&app.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!app.0.join("dist/script.js").exists());
    compile(&app.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let module = fs::read_to_string(app.0.join("dist/App.js")).unwrap();
    assert!(module.contains("ply$init();"), "{module}");
    assert!(module.contains("function spare"), "{module}");
    assert!(!module.contains("plyIsEntry"), "{module}");
    assert!(!module.contains("import.meta"), "{module}");
    let script = fs::read_to_string(app.0.join("dist/script.js")).unwrap();
    assert!(script.contains("class Marker"), "{script}");
    assert!(script.contains("function inner"), "{script}");
    assert!(script.contains("function ping"), "{script}");
    assert!(script.contains("function touch"), "{script}");
    assert!(!script.contains("function spare"), "{script}");
    assert!(!script.contains("function boom"), "{script}");
    assert!(!script.contains("boom.txt"), "{script}");
    assert!(script.contains("ply$init();"), "{script}");
    assert!(!script.contains("from \"node:"), "{script}");
    assert!(!script.contains("import.meta"), "{script}");
    assert!(!script.contains("plyIsEntry"), "{script}");
    assert!(
        !script.contains("\nexport ") && !script.contains("\nimport "),
        "{script}"
    );
    assert!(!app.0.join("dist/run.js").exists());

    let plain = Temp::new("page-plain");
    fs::write(plain.0.join("script.js"), &script).unwrap();
    let checked = Command::new("node")
        .arg("--check")
        .arg(plain.0.join("script.js"))
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&checked.stderr)
    );

    let importer = app.0.join("use.mjs");
    fs::write(&importer, "import { ping } from \"./dist/Face.js\";\nif (typeof ping !== \"function\") throw new Error(\"ping\");\n").unwrap();
    let imported = Command::new("node")
        .arg(&importer)
        .current_dir(&app.0)
        .output()
        .unwrap();
    assert!(
        imported.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&imported.stderr)
    );
    assert!(!app_mark.exists(), "import of Face ran App");
    assert!(!boom_mark.exists(), "import called the dependency main");

    let ran = Command::new("node")
        .arg(app.0.join("dist/script.js"))
        .current_dir(&app.0)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(fs::read_to_string(&app_mark).unwrap(), "ran\n");
    assert!(!boom_mark.exists(), "page called the dependency main");

    fs::remove_file(&app_mark).unwrap();
    let module_run = Command::new("node")
        .arg(app.0.join("dist/App.js"))
        .output()
        .unwrap();
    assert!(
        module_run.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&module_run.stderr)
    );
    assert_eq!(fs::read_to_string(&app_mark).unwrap(), "ran\n");
    assert!(!boom_mark.exists());
}

#[test]
fn compile_flags_choose_the_entry_and_the_script() {
    let temp = Temp::new("page-flags");
    let original = "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"App\", \"foreign\": \"foreign\" }\n}\n";
    temp.write("package.json", original);
    let boom = temp.0.join("boom.txt");
    let ping = temp.0.join("ping.txt");
    let boom_lit = serde_json::to_string(&boom.to_string_lossy().into_owned()).unwrap();
    let ping_lit = serde_json::to_string(&ping.to_string_lossy().into_owned()).unwrap();
    temp.write(
        "src/App.ply",
        ".foreign boom ( -- Unit ) ;\n\n.def spare ( -- Unit ) unit ;\n\n.run boom drop ;\n",
    );
    temp.write(
        "src/Data/Ping.ply",
        ".foreign ping ( -- Unit ) ;\n\n.def spare ( -- Unit ) unit ;\n\n.run ping drop ;\n",
    );
    temp.write(
        "foreign/App.js",
        &format!(
            "export function boom() {{\n  globalThis.process.getBuiltinModule(\"fs\").appendFileSync({boom_lit}, \"boom\\n\");\n}}\n"
        ),
    );
    temp.write(
        "foreign/Data/Ping.js",
        &format!(
            "export function ping() {{\n  globalThis.process.getBuiltinModule(\"fs\").appendFileSync({ping_lit}, \"ping\\n\");\n}}\n"
        ),
    );
    compile_with(
        &temp.0,
        &CompileFlags {
            entry: Some("Data/Ping".to_string()),
            out: Some("page/Ping.js".to_string()),
            foreign: None,
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    assert!(!temp.0.join("dist/script.js").exists());
    assert!(temp.0.join("dist/App.js").is_file());
    assert!(temp.0.join("dist/Data/Ping.js").is_file());
    let script = fs::read_to_string(temp.0.join("page/Ping.js")).unwrap();
    assert!(script.contains("function ping"), "{script}");
    assert!(!script.contains("function boom"), "{script}");
    assert!(!script.contains("function spare"), "{script}");
    assert!(script.contains("ply$init();"), "{script}");
    assert!(
        !script.contains("\nimport ") && !script.contains("\nexport "),
        "{script}"
    );
    let ran = Command::new("node")
        .arg(temp.0.join("page/Ping.js"))
        .current_dir(&temp.0)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(fs::read_to_string(&ping).unwrap(), "ping\n");
    assert!(!boom.exists());

    compile(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let page = fs::read_to_string(temp.0.join("dist/script.js")).unwrap();
    assert!(page.contains("function boom"), "{page}");
    assert!(!page.contains("function ping"), "{page}");
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );

    let missing = compile_with(
        &temp.0,
        &CompileFlags {
            entry: Some("Missing".to_string()),
            ..CompileFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(missing.code, "PL0124", "{}", missing.render());
    let escaped = compile_with(
        &temp.0,
        &CompileFlags {
            out: Some("../page.js".to_string()),
            ..CompileFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(escaped.code, "PL0138", "{}", escaped.message);
    let absolute = compile_with(
        &temp.0,
        &CompileFlags {
            out: Some("/tmp/page.js".to_string()),
            ..CompileFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(absolute.code, "PL0138");
    let overlap = compile_with(
        &temp.0,
        &CompileFlags {
            foreign: Some("src".to_string()),
            ..CompileFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(overlap.code, "PL0106", "{}", overlap.message);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
}

#[test]
fn compile_roots_a_place_when_the_module_has_no_main() {
    let temp = Temp::new("page-place");
    let mark = temp.0.join("ran.txt");
    let lit = serde_json::to_string(&mark.to_string_lossy().into_owned()).unwrap();
    temp.write(
        "package.json",
        "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"Isle\", \"foreign\": \"foreign\" }\n}\n",
    );
    temp.write(
        "src/Face.ply",
        "..foreign ping ( -- Unit ) ;\n\n.def hidden ( -- Unit ) unit ;\n",
    );
    temp.write(
        "src/Isle.ply",
        ".use \"Face\" ping ;\n\n.foreign boom ( -- Unit ) ;\n\n.def spare ( -- Unit ) boom ;\n\n.val offered ( Unit ) ping ;\n",
    );
    temp.write(
        "foreign/Face.js",
        &format!(
            "import {{ inner }} from \"./Inner.js\"\nexport function ping() {{\n  inner();\n  globalThis.process.getBuiltinModule(\"fs\").appendFileSync({lit}, \"ran\\n\");\n}}\n"
        ),
    );
    temp.write("foreign/Inner.js", "export function inner() {}\n");
    temp.write("foreign/Isle.js", "export function boom() {}\n");
    compile(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let script = fs::read_to_string(temp.0.join("dist/script.js")).unwrap();
    assert!(script.contains("function ping"), "{script}");
    assert!(script.contains("function inner"), "{script}");
    assert!(script.contains("ply$var$offered"), "{script}");
    assert!(script.contains("ply$init();"), "{script}");
    assert!(!script.contains("function hidden"), "{script}");
    assert!(!script.contains("function spare"), "{script}");
    assert!(!script.contains("function boom"), "{script}");
    assert!(!script.contains(".main("), "{script}");
    assert!(!script.contains("from \"node:"), "{script}");
    assert!(
        !script.contains("\nimport ") && !script.contains("\nexport "),
        "{script}"
    );
    let ran = Command::new("node")
        .arg(temp.0.join("dist/script.js"))
        .current_dir(&temp.0)
        .output()
        .unwrap();
    assert!(
        ran.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(fs::read_to_string(&mark).unwrap(), "ran\n");

    // Module variable with inferred type + additional top-level statement both run in `ply$init`.
    temp.write(
        "src/Isle.ply",
        ".use \"Face\" ping ;\n\n.def helper ( -- Unit ) ping ;\n\n.val offered ( Unit ) ping ;\n.run helper drop ;\n",
    );
    fs::remove_file(&mark).unwrap();
    compile(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let both = fs::read_to_string(temp.0.join("dist/script.js")).unwrap();
    assert!(both.contains("ply$init();"), "{both}");
    assert!(both.contains("ply$var$offered"), "{both}");
    assert!(both.contains("function ping"), "{both}");
    let again = Command::new("node")
        .arg(temp.0.join("dist/script.js"))
        .current_dir(&temp.0)
        .output()
        .unwrap();
    assert!(
        again.status.success(),
        "stderr:\n{}",
        String::from_utf8_lossy(&again.stderr)
    );
    assert_eq!(fs::read_to_string(&mark).unwrap(), "ran\nran\n");

    // Without any top-level code (not even a module variable), compile fails with PL0129.
    temp.write(
        "src/Isle.ply",
        ".use \"Face\" ping ;\n\n.def onlyWord ( -- Unit ) ping ;\n",
    );
    let err = compile(&temp.0).unwrap_err();
    assert_eq!(err.code, "PL0129", "{}", err.render());
}

#[test]
fn build_flags_override_one_run() {
    let temp = Temp::new("build-flags");
    let original = "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"App\", \"foreign\": \"foreign\" },\n  \"exports\": {\n    \"./keep\": \"./keep.js\"\n  }\n}\n";
    temp.write("package.json", original);
    temp.write("src/App.ply", "..foreign add ( Num Num -- Num ) ;\n");
    temp.write(
        "src/Data/Num.ply",
        "..def id ( Num -- Num ) dup drop ;\n",
    );
    temp.write("foreign/App.js", "export function other() { return 0; }\n");
    temp.write(
        "host/App.js",
        "export function add(a, b) { return a + b; }\n",
    );
    let missing = build(&temp.0).unwrap_err();
    assert_eq!(missing.code, "PL0108", "{}", missing.message);
    build_with(
        &temp.0,
        &BuildFlags {
            foreign: Some("host".to_string()),
            out: Some("built".to_string()),
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    assert!(!temp.0.join("dist").exists());
    let js = fs::read_to_string(temp.0.join("built/App.js")).unwrap();
    assert!(js.contains("host/App.js"), "{js}");
    assert!(!js.contains("foreign/App.js"), "{js}");
    node(
        &temp.0,
        "import { add } from \"./built/App.js\";\nif (add(1, 2) !== 3) throw new Error(String(add(1, 2)));\n",
    );

    let same = build_with(
        &temp.0,
        &BuildFlags {
            out: Some("src".to_string()),
            ..BuildFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(same.code, "PL0104", "{}", same.message);
    let nested = build_with(
        &temp.0,
        &BuildFlags {
            out: Some("foreign".to_string()),
            ..BuildFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(nested.code, "PL0106", "{}", nested.message);
    let left = build_with(
        &temp.0,
        &BuildFlags {
            foreign: Some("../host".to_string()),
            ..BuildFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(left.code, "PL0138", "{}", left.message);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );

    build_with(
        &temp.0,
        &BuildFlags {
            entry: Some("Data/Num".to_string()),
            out: Some("built".to_string()),
            foreign: Some("host".to_string()),
            exports: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(temp.0.join("package.json")).unwrap();
    assert_eq!(written, original);
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    assert_eq!(
        value
            .get("ply")
            .and_then(|ply| ply.get("entry"))
            .and_then(|item| item.as_str()),
        Some("App"),
        "{written}"
    );
    assert_eq!(
        value
            .get("ply")
            .and_then(|ply| ply.get("out"))
            .and_then(|item| item.as_str()),
        None,
        "{written}"
    );
    assert_eq!(
        value
            .get("ply")
            .and_then(|ply| ply.get("foreign"))
            .and_then(|item| item.as_str()),
        Some("foreign"),
        "{written}"
    );
    let exports = value.get("exports").unwrap();
    assert_eq!(
        exports.get("./keep").and_then(|item| item.as_str()),
        Some("./keep.js")
    );
    assert!(exports.get(".").is_none(), "{written}");
    assert!(exports.get("./App").is_none(), "{written}");
    assert!(exports.get("./Data/Num").is_none(), "{written}");
    assert!(temp.0.join("built/Data/Num.js").is_file());
}

#[test]
fn exports_check_leaves_the_file_until_the_map_is_settled() {
    let temp = Temp::new("exports-check");
    let original = "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"out\": \"dist\" },\n  \"exports\": {\n    \"./Css\": {\n      \"ply\": \"./dist/Css.d.ply\",\n      \"import\": \"./dist/Old.js\",\n      \"default\": \"./dist/Css.js\"\n    },\n    \"./Old\": {\n      \"ply\": \"./dist/Old.d.ply\",\n      \"import\": \"./dist/Old.js\"\n    },\n    \"./KitLive\": {\n      \"import\": \"./foreign/Data/KitLive.js\"\n    }\n  }\n}\n";
    temp.write("package.json", original);
    temp.write(
        "src/Css.ply",
        "..def color ( Num -- Num ) dup drop ;\n",
    );
    temp.write(
        "src/Hidden.ply",
        ".def step ( Num -- Num ) dup drop ;\n",
    );
    let flags = BuildFlags {
        exports: true,
        export_check: true,
        ..BuildFlags::default()
    };
    let drift =
        build_with(&temp.0, &flags).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(drift);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    assert!(temp.0.join("dist/Css.js").is_file());
    assert!(!temp.0.join("dist/Hidden.js").is_file());
    assert!(!temp.0.join("dist/Hidden.d.ply").is_file());

    build_exports(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let expected = "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"out\": \"dist\" },\n  \"exports\": {\n    \"./Css\": {\n      \"ply\": \"./dist/Css.d.ply\",\n      \"import\": \"./dist/Css.js\",\n      \"default\": \"./dist/Css.js\"\n    },\n    \"./KitLive\": {\n      \"import\": \"./foreign/Data/KitLive.js\"\n    }\n  }\n}\n";
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        expected
    );
    let settled =
        build_with(&temp.0, &flags).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!settled);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        expected
    );
    let added = build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            export_check: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!added);
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        expected
    );
}

#[test]
fn exports_paths_come_from_disk_out() {
    let temp = Temp::new("exports-disk-out");
    temp.write(
        "package.json",
        "{\n  \"ply\": { \"language\": 3, \"out\": \"out\" },\n  \"exports\": {\n    \"./App\": { \"ply\": \"./dist/App.d.ply\", \"import\": \"./dist/App.js\" }\n  }\n}\n",
    );
    temp.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    build_with(
        &temp.0,
        &BuildFlags {
            out: Some("built".to_string()),
            exports: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(temp.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    assert_eq!(
        value["exports"]["./App"]["ply"].as_str(),
        Some("./out/App.d.ply"),
        "{written}"
    );
    assert_eq!(
        value["exports"]["./App"]["import"].as_str(),
        Some("./out/App.js"),
        "{written}"
    );
    assert_eq!(value["ply"]["out"].as_str(), Some("out"), "{written}");
    assert!(temp.0.join("built/App.js").is_file());
    assert!(!temp.0.join("out").exists());
}

#[test]
fn exports_root_follows_a_listed_entry() {
    let listed = Temp::new("exports-dot");
    listed.write(
        "package.json",
        "{\n  \"type\": \"module\",\n  \"ply\": { \"language\": 3, \"entry\": \"App\" },\n  \"exports\": {\n    \"./App\": { \"ply\": \"./dist/App.d.ply\", \"import\": \"./dist/App.js\" },\n    \".\": { \"ply\": \"./dist/Old.d.ply\", \"import\": \"./dist/Old.js\" }\n  }\n}\n",
    );
    listed.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    build_exports(&listed.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(listed.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    assert_eq!(
        value["exports"]["."]["ply"].as_str(),
        Some("./dist/App.d.ply"),
        "{written}"
    );
    assert_eq!(
        value["exports"]["."]["import"].as_str(),
        Some("./dist/App.js"),
        "{written}"
    );
    assert_eq!(
        value["exports"]["./App"]["ply"].as_str(),
        Some("./dist/App.d.ply"),
        "{written}"
    );
    assert_eq!(value["ply"]["entry"].as_str(), Some("App"), "{written}");

    let added = Temp::new("exports-dot-add");
    added.write(
        "package.json",
        "{\n  \"ply\": { \"language\": 3, \"entry\": \"App\" },\n  \"exports\": {\n    \"./keep\": \"./keep.js\"\n  }\n}\n",
    );
    added.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    build_with(
        &added.0,
        &BuildFlags {
            exports: true,
            export_modules: vec!["./App".to_string()],
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let written = fs::read_to_string(added.0.join("package.json")).unwrap();
    let value: serde_json::Value = serde_json::from_str(&written).unwrap();
    assert_eq!(
        value["exports"]["./keep"].as_str(),
        Some("./keep.js"),
        "{written}"
    );
    assert_eq!(
        value["exports"]["./App"]["import"].as_str(),
        Some("./dist/App.js"),
        "{written}"
    );
    assert_eq!(
        value["exports"]["."]["ply"].as_str(),
        Some("./dist/App.d.ply"),
        "{written}"
    );
}

#[test]
fn exports_reject_a_missing_module_before_writing() {
    let temp = Temp::new("exports-missing");
    let original = "{\n  \"ply\": { \"language\": 3 }\n}\n";
    temp.write("package.json", original);
    temp.write("src/App.ply", "..def id ( Num -- Num ) dup drop ;\n");
    let error = build_with(
        &temp.0,
        &BuildFlags {
            exports: true,
            export_modules: vec!["Missing".to_string()],
            ..BuildFlags::default()
        },
    )
    .unwrap_err();
    assert_eq!(error.message, "module Missing is not a source file");
    assert_eq!(
        fs::read_to_string(temp.0.join("package.json")).unwrap(),
        original
    );
    assert!(!temp.0.join("dist").exists());
}

#[test]
fn compile_rejects_a_bad_package() {
    let temp = Temp::new("page-bad");
    temp.write(
        "package.json",
        r#"{ "ply": { "language": 3, "target": "web" } }"#,
    );
    let error = check_package(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0127", "{}", error.message);
    assert_eq!(error.message, "package.json ply.target is not a field");
    temp.write(
        "package.json",
        r#"{ "ply": { "language": 3, "target": "node" } }"#,
    );
    let error = check_package(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0127");
    temp.write(
        "package.json",
        r#"{ "ply": { "language": 3, "target": 1 } }"#,
    );
    let error = check_package(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0127");

    temp.write("package.json", r#"{ "ply": { "language": 3 } }"#);
    temp.write("src/App.ply", ".run unit drop ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0129", "{}", error.render());
    assert!(!temp.0.join("dist").exists());

    temp.write(
        "package.json",
        r#"{ "ply": { "language": 3, "entry": "App" } }"#,
    );
    temp.write("src/App.ply", ".def idle ( -- Unit ) unit ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0129", "{}", error.render());

    // Defining a `main` word without top-level executable code checks fine but fails `compile` with PL0129.
    temp.write("src/App.ply", ".def main ( -- Num ) 1 ;\n");
    check_package(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0129", "{}", error.render());

    temp.write(
        "src/App.ply",
        ".foreign touch ( -- Unit ) ;\n\n.run touch drop ;\n",
    );
    temp.write(
        "foreign/App.js",
        "import { readFileSync } from \"node:fs\";\nexport function touch() { readFileSync(\"x\"); }\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist/script.js").exists());
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0130", "{}", error.render());
    assert!(error.message.contains("node:fs"), "{}", error.message);
    assert!(!temp.0.join("dist/script.js").exists());

    temp.write("foreign/App.js", "export default function touch() {}\n");
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0130", "{}", error.message);
    assert!(
        error.message.contains("export default"),
        "{}",
        error.message
    );

    temp.write(
        "foreign/App.js",
        "import { x } from \"left-pad\";\nexport function touch() { return x; }\n",
    );
    let error = compile(&temp.0).unwrap_err();
    assert_eq!(error.code, "PL0130", "{}", error.message);
    assert!(error.message.contains("left-pad"), "{}", error.message);
    assert!(!temp.0.join("dist/script.js").exists());
}

#[test]
fn a_place_keeps_one_frame_stack_in_its_defining_module() {
    let exports = r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./Door": { "ply": "./dist/Door.d.ply", "import": "./dist/Door.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" },
    "./Floor": { "ply": "./dist/Floor.d.ply", "import": "./dist/Floor.js" },
    "./Alias": { "ply": "./dist/Alias.d.ply", "import": "./dist/Alias.js" },
    "./Use": { "ply": "./dist/Use.d.ply", "import": "./dist/Use.js" }
"#;
    let temp = Temp::new("place");
    temp.write("package.json", &package_json(exports));
    temp.write(
        "src/Lib.ply",
        "\
..var base ( Num ) 10 ;
..var count ( Num ) 0 ;
",
    );
    temp.write(
        "src/Door.ply",
        "..use \"Lib\" base count ;\n",
    );
    temp.write(
        "src/App.ply",
        "\
.use \"Lib\" base count ;

..def read ( -- Num ) base ;

..def store ( Num -- ) .base = ;

..def readCount ( -- Num ) count ;

..def setCount ( Num -- ) .count = ;
",
    );
    temp.write(
        "src/Floor.ply",
        "\
.use \"Lib\" base .floor ;

..def read ( -- Num ) floor ;

..def set ( Num -- ) .floor = ;
",
    );
    temp.write(
        "src/Alias.ply",
        "\
.use \"Lib\" .L ;

..def read ( -- Num ) L/base ;

..def set ( Num -- ) .L/base = ;
",
    );
    temp.write(
        "src/Use.ply",
        "\
.use \"Door\" base count ;

..def readThrough ( -- Num ) count ;

..def setThrough ( Num -- ) .base = ;
",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let lib = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    assert!(lib.contains("let ply$var$base;"), "{lib}");
    assert!(lib.contains("let ply$var$count;"), "{lib}");
    assert!(lib.contains("export function base()"), "{lib}");
    assert!(lib.contains("export function ply_set_base(value)"), "{lib}");
    assert!(lib.contains("export function count()"), "{lib}");
    assert!(lib.contains("export function ply_set_count(value)"), "{lib}");
    assert!(lib.contains("function ply$init("), "{lib}");
    assert!(lib.contains("ply$init();"), "{lib}");
    assert!(!lib.contains("export function ply$init"), "{lib}");

    let iface = fs::read_to_string(temp.0.join("dist/Lib.d.ply")).unwrap();
    assert!(iface.starts_with(".language 3 ;\n"), "{iface}");
    assert!(iface.contains("..var base ( Num ) ;\n"), "{iface}");
    assert!(iface.contains("..var count ( Num ) ;\n"), "{iface}");
    assert!(!iface.contains("10"), "{iface}");
    crate::parse(&iface, crate::ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Lib.d.ply", &iface)));

    let door = fs::read_to_string(temp.0.join("dist/Door.js")).unwrap();
    assert!(
        door.contains("export { base, count } from \"./Lib.js\";"),
        "{door}"
    );
    assert!(!door.contains("ply_set_base"), "{door}");

    let app = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(app.contains("ply_set_base"), "{app}");
    assert!(app.contains("ply_set_count"), "{app}");
    assert!(app.contains("from \"./Lib.js\""), "{app}");

    let floor = fs::read_to_string(temp.0.join("dist/Floor.js")).unwrap();
    assert!(floor.contains("base as floor"), "{floor}");
    assert!(floor.contains("ply_set_base as ply_set_floor"), "{floor}");
    assert!(floor.contains("from \"./Lib.js\""), "{floor}");

    let alias = fs::read_to_string(temp.0.join("dist/Alias.js")).unwrap();
    assert!(alias.contains("base as L$base"), "{alias}");
    assert!(alias.contains("ply_set_base as ply_set_L$base"), "{alias}");
    assert!(alias.contains("from \"./Lib.js\""), "{alias}");

    let use_js = fs::read_to_string(temp.0.join("dist/Use.js")).unwrap();
    assert!(use_js.contains("from \"./Door.js\""), "{use_js}");
    assert!(use_js.contains("ply_set_base"), "{use_js}");
    assert!(use_js.contains("from \"./Lib.js\""), "{use_js}");
    assert!(
        !use_js.contains("ply_set_base } from \"./Door.js\""),
        "{use_js}"
    );

    node(
        &temp.0,
        "\
import { base, count } from \"./dist/Lib.js\";
import { read, store, readCount, setCount } from \"./dist/App.js\";
if (base() !== 10 || read() !== 10) throw new Error(\"init base\");
if (count() !== 0 || readCount() !== 0) throw new Error(\"init count\");
store(7);
if (base() !== 7 || read() !== 7) throw new Error(\"store\");
setCount(42);
if (count() !== 42 || readCount() !== 42) throw new Error(\"setCount\");
",
    );
    node(
        &temp.0,
        "\
import { base } from \"./dist/Lib.js\";
import { read, set } from \"./dist/Floor.js\";
if (read() !== 10) throw new Error(\"floor\");
set(6);
if (base() !== 6 || read() !== 6) throw new Error(\"set\");
",
    );
    node(
        &temp.0,
        "\
import { base } from \"./dist/Lib.js\";
import { read, set } from \"./dist/Alias.js\";
if (read() !== 10) throw new Error(\"alias\");
set(9);
if (base() !== 9 || read() !== 9) throw new Error(\"alias set\");
",
    );
    node(
        &temp.0,
        "\
import { base } from \"./dist/Lib.js\";
import { readThrough, setThrough } from \"./dist/Use.js\";
if (readThrough() !== 0) throw new Error(\"facade read\");
setThrough(5);
if (base() !== 5) throw new Error(\"facade set\");
",
    );

    // Consumer package reading the `.d.ply` interface (including inferred `count`) works under Node.
    let consumer = Temp::new("place-consumer");
    consumer.write(
        "package.json",
        r#"{
  "name": "consumer",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "dependencies": { "@demo/vars": "1.0.0" }
}"#,
    );
    let dep = consumer.0.join("node_modules/@demo/vars");
    fs::create_dir_all(dep.join("dist")).unwrap();
    fs::write(
        dep.join("package.json"),
        r#"{
  "name": "@demo/vars",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": {
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" }
  }
}"#,
    )
    .unwrap();
    for file in ["Lib.d.ply", "Lib.js"] {
        fs::copy(temp.0.join("dist").join(file), dep.join("dist").join(file)).unwrap();
    }
    consumer.write(
        "src/Client.ply",
        "\
.use \"@demo/vars/Lib\" count ;

..def get ( -- Num ) count ;

..def put ( Num -- ) .count = ;
",
    );
    build(&consumer.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &consumer.0,
        "\
import { get, put } from \"./dist/Client.js\";
if (get() !== 0) throw new Error(\"pkg init\");
put(99);
if (get() !== 99) throw new Error(\"pkg put\");
",
    );
}

fn touch_js(mark: &std::path::Path) -> String {
    let mark_lit = serde_json::to_string(&mark.to_string_lossy().into_owned()).unwrap();
    format!(
        "import {{ appendFileSync }} from \"node:fs\";\nexport function touch() {{ appendFileSync({mark_lit}, \"ran\\n\"); }}\n"
    )
}

fn watch_pair(label: &str) -> Temp {
    let temp = Temp::new(label);
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Lib": { "ply": "./dist/Lib.d.ply", "import": "./dist/Lib.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp
}

#[test]
fn a_body_edit_rewrites_one_module() {
    let temp = watch_pair("watch-body");
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 1 ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Lib\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    let mut session =
        super::open_built(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let lib_before = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    let app_before = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 2 ;\n");
    session
        .refresh_path(&temp.0.join("src/Lib.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let lib_after = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    let app_after = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert_ne!(lib_before, lib_after);
    assert!(lib_after.contains('2'), "{lib_after}");
    assert_eq!(app_before, app_after);
}

#[test]
fn a_published_word_rewrites_the_importer() {
    let temp = watch_pair("watch-face");
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 1 ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Lib\" .Lib ;\n\n..def use ( -- Num ) Lib/answer ;\n",
    );
    let mut session =
        super::open_built(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let app_before = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(!app_before.contains("extra"), "{app_before}");
    temp.write(
        "src/Lib.ply",
        "..def answer ( -- Num ) 1 ;\n\n..def extra ( -- Num ) 3 ;\n",
    );
    session
        .refresh_path(&temp.0.join("src/Lib.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let app_after = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    let lib_after = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    assert!(lib_after.contains("extra"), "{lib_after}");
    assert!(!app_after.contains("extra"), "{app_after}");
    assert_eq!(app_before, app_after);
    temp.write("src/Lib.ply", "..def extra ( -- Num ) 3 ;\n");
    let error = session
        .refresh_path(&temp.0.join("src/Lib.ply"))
        .unwrap_err();
    assert_eq!(error.code, "PL0054", "{}", error.render());
    assert!(error.message.contains("Lib/answer"), "{}", error.render());
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/App.js")).unwrap(),
        app_before
    );
}

#[test]
fn a_check_error_keeps_the_previous_javascript() {
    let temp = watch_pair("watch-error");
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 1 ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Lib\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    let mut session =
        super::open_built(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let lib_before = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    let app_before = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    temp.write("src/Lib.ply", "..def answer ( -- Num ) \"no\" ;\n");
    let error = session
        .refresh_path(&temp.0.join("src/Lib.ply"))
        .unwrap_err();
    assert!(!error.code.is_empty(), "{}", error.render());
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap(),
        lib_before
    );
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/App.js")).unwrap(),
        app_before
    );
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 4 ;\n");
    session
        .refresh_path(&temp.0.join("src/Lib.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    let lib_after = fs::read_to_string(temp.0.join("dist/Lib.js")).unwrap();
    assert_ne!(lib_after, lib_before);
    assert!(lib_after.contains('4'), "{lib_after}");
    assert_eq!(
        fs::read_to_string(temp.0.join("dist/App.js")).unwrap(),
        app_before
    );
}

#[test]
fn a_deleted_source_removes_its_output_directory() {
    let temp = Temp::new("watch-gone");
    temp.write(
        "package.json",
        &package_json(
            r#""./Keep": { "ply": "./dist/Keep.d.ply", "import": "./dist/Keep.js" }"#,
        ),
    );
    temp.write("src/Keep.ply", "..def id ( Int -- Int ) dup drop ;\n");
    temp.write(
        "src/Old/Gone.ply",
        "..def id ( Int -- Int ) dup drop ;\n",
    );
    let mut session =
        super::open_built(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(temp.0.join("dist/Old/Gone.js").is_file());
    assert!(temp.0.join("dist/Old/Gone.d.ply").is_file());
    let parent = fs::canonicalize(temp.0.join("src/Old")).unwrap();
    fs::remove_file(temp.0.join("src/Old/Gone.ply")).unwrap();
    session
        .refresh_path(&parent.join("Gone.ply"))
        .unwrap_or_else(|error| panic!("{}", error.render()));
    assert!(!temp.0.join("dist/Old").exists());
    assert!(temp.0.join("dist/Keep.js").is_file());
    assert!(temp.0.join("dist/Keep.d.ply").is_file());
}

#[test]
fn watch_rejects_exports() {
    let temp = watch_pair("watch-exports");
    temp.write("src/Lib.ply", "..def answer ( -- Num ) 1 ;\n");
    temp.write(
        "src/App.ply",
        ".use \"Lib\" answer ;\n\n..def use ( -- Num ) answer ;\n",
    );
    let error = super::build_watch(
        &temp.0,
        &BuildFlags {
            exports: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_err();
    assert!(error.render().contains("--watch"), "{}", error.render());
    assert!(!temp.0.join("dist/Lib.js").exists());
}

#[test]
fn newtype_instance_forwarding_works_across_modules_and_interfaces() {
    let temp = Temp::new("newtype-forward");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Eq": { "ply": "./dist/Eq.d.ply", "import": "./dist/Eq.js" },
    "./Sum": { "ply": "./dist/Sum.d.ply", "import": "./dist/Sum.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Eq.ply",
        ".foreign eqNum ( Num Num -- Bool ) ;\n\n..class Eq a .eq ( a a -- Bool ) ;\n\n.impl Eq Num .eq eqNum ;\n",
    );
    temp.write(
        "foreign/Eq.js",
        "export function eqNum(a, b) { return a === b; }\n",
    );
    temp.write(
        "src/Sum.ply",
        ".use \"Eq\" Eq ;\n\n..newtype Sum a = a ;\n..newtype Age = Num ;\n\n.impl Eq a => Eq (Sum a) == ;\n.impl Eq Age == ;\n",
    );
    temp.write(
        "src/App.ply",
        ".use \"Eq\" eq ;\n.use \"Sum\" Sum Age ;\n\n..def sameSum ( (Sum Num) (Sum Num) -- Bool ) eq ;\n\n..def sameAge ( Age Age -- Bool ) eq ;\n",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let sum_iface = fs::read_to_string(temp.0.join("dist/Sum.d.ply")).unwrap();
    assert!(sum_iface.contains(".impl Eq a => Eq (Sum a) == ;"), "{sum_iface}");
    assert!(sum_iface.contains(".impl Eq Age == ;"), "{sum_iface}");
    crate::parse(&sum_iface, crate::ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Sum.d.ply", &sum_iface)));

    let app_js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(app_js.contains("import { eqNum } from \"./Eq.js\";"), "{app_js}");
    node(
        &temp.0,
        "import { sameSum, sameAge } from \"./dist/App.js\";\nif (!sameSum(4, 4) || sameSum(4, 5)) throw new Error(\"sum\");\nif (!sameAge(7, 7) || sameAge(7, 8)) throw new Error(\"age\");\n",
    );

    // Consumer package reading the compiled `.d.ply` interfaces works identically.
    let consumer = Temp::new("newtype-forward-consumer");
    consumer.write(
        "package.json",
        r#"{
  "name": "consumer",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "dependencies": { "@demo/sum": "1.0.0" }
}"#,
    );
    let dep = consumer.0.join("node_modules/@demo/sum");
    fs::create_dir_all(dep.join("dist")).unwrap();
    fs::write(
        dep.join("package.json"),
        r#"{
  "name": "@demo/sum",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": {
    "./Eq": { "ply": "./dist/Eq.d.ply", "import": "./dist/Eq.js" },
    "./Sum": { "ply": "./dist/Sum.d.ply", "import": "./dist/Sum.js" }
  }
}"#,
    )
    .unwrap();
    for file in ["Eq.d.ply", "Eq.js", "Sum.d.ply", "Sum.js"] {
        fs::copy(temp.0.join("dist").join(file), dep.join("dist").join(file)).unwrap();
    }
    fs::create_dir_all(dep.join("foreign")).unwrap();
    fs::copy(temp.0.join("foreign/Eq.js"), dep.join("foreign/Eq.js")).unwrap();
    consumer.write(
        "src/Use.ply",
        ".use \"@demo/sum/Eq\" eq ;\n.use \"@demo/sum/Sum\" Sum ;\n\n..def check ( (Sum Num) (Sum Num) -- Bool ) eq ;\n",
    );
    build(&consumer.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &consumer.0,
        "import { check } from \"./dist/Use.js\";\nif (!check(3, 3) || check(3, 4)) throw new Error(\"pkg\");\n",
    );
}

#[test]
fn inline_instance_method_quotations_work_across_modules_and_interfaces() {
    let temp = Temp::new("inline-instance");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Eq": { "ply": "./dist/Eq.d.ply", "import": "./dist/Eq.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Eq.ply",
        "\
..class Eq a .eq ( a a -- Bool ) ;

.impl Eq Bool
  .eq [
    true true -> drop drop true,
    false false -> drop drop true,
    _ _ -> drop drop false
  ]
;

..def same ( a. Eq a => a a -- Bool ) eq ;
",
    );
    temp.write(
        "src/App.ply",
        "\
.use \"Eq\" eq same ;

..def bothDirect ( Bool Bool -- Bool ) eq ;

..def bothPoly ( Bool Bool -- Bool ) same ;
",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));

    let synth = "ply_inst_Eq_Bool_eq".to_string();
    let eq_js = fs::read_to_string(temp.0.join("dist/Eq.js")).unwrap();
    assert!(
        eq_js.contains(&format!("export function {synth}(")),
        "{eq_js}"
    );

    let eq_iface = fs::read_to_string(temp.0.join("dist/Eq.d.ply")).unwrap();
    assert!(eq_iface.starts_with(".language 3 ;\n"), "{eq_iface}");
    assert!(eq_iface.contains(&synth), "{eq_iface}");
    assert!(eq_iface.contains(".impl Eq Bool"), "{eq_iface}");
    crate::parse(&eq_iface, crate::ParseMode::Interface)
        .unwrap_or_else(|error| panic!("{}", error.render("Eq.d.ply", &eq_iface)));

    let app_js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(app_js.contains(&synth), "{app_js}");
    assert!(app_js.contains("from \"./Eq.js\""), "{app_js}");

    node(
        &temp.0,
        "\
import { bothDirect, bothPoly } from \"./dist/App.js\";
if (bothDirect(true, true) !== true || bothDirect(false, false) !== true || bothDirect(true, false) !== false) {
  throw new Error(\"direct\");
}
if (bothPoly(true, true) !== true || bothPoly(false, false) !== true || bothPoly(false, true) !== false) {
  throw new Error(\"poly\");
}
",
    );

    // Consumer package reading the `.d.ply` interface with synthesized inline method words works under Node.
    let consumer = Temp::new("inline-instance-consumer");
    consumer.write(
        "package.json",
        r#"{
  "name": "consumer",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "dependencies": { "@demo/eq": "1.0.0" }
}"#,
    );
    let dep = consumer.0.join("node_modules/@demo/eq");
    fs::create_dir_all(dep.join("dist")).unwrap();
    fs::write(
        dep.join("package.json"),
        r#"{
  "name": "@demo/eq",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": {
    "./Eq": { "ply": "./dist/Eq.d.ply", "import": "./dist/Eq.js" }
  }
}"#,
    )
    .unwrap();
    for file in ["Eq.d.ply", "Eq.js"] {
        fs::copy(temp.0.join("dist").join(file), dep.join("dist").join(file)).unwrap();
    }
    consumer.write(
        "src/Use.ply",
        "\
.use \"@demo/eq/Eq\" same ;

..def check ( Bool Bool -- Bool ) same ;
",
    );
    build(&consumer.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &consumer.0,
        "\
import { check } from \"./dist/Use.js\";
if (check(true, true) !== true || check(true, false) !== false) throw new Error(\"pkg\");
",
    );
}

#[test]
fn inline_higher_order_and_shadowed_var_instances_roundtrip_via_interface() {
    let lib = Temp::new("inline-ho-lib");
    lib.write(
        "package.json",
        r#"{
  "name": "@demo/ho",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 }
}"#,
    );
    lib.write(
        "src/Either.ply",
        "\
..class Functor f
  .map ( (f a) (a -- b) -- (f b) )
;

..data Either a b | Left a | Right b ;

.impl Functor (Either a)
  .map [
    Right _ -> [ Right>> ] dip call Right,
    Left _ -> drop Left>> Left
  ]
;
",
    );
    build(&lib.0).unwrap_or_else(|error| panic!("{}", error.render()));
    let iface = fs::read_to_string(lib.0.join("dist/Either.d.ply")).unwrap();
    assert!(!iface.contains(".._"), "interface must not contain .._:\n{iface}");

    let consumer = Temp::new("inline-ho-consumer");
    consumer.write(
        "package.json",
        r#"{
  "name": "consumer",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "dependencies": { "@demo/ho": "1.0.0" }
}"#,
    );
    let dep = consumer.0.join("node_modules/@demo/ho");
    fs::create_dir_all(dep.join("dist")).unwrap();
    fs::write(
        dep.join("package.json"),
        r#"{
  "name": "@demo/ho",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "language": 3 },
  "exports": {
    "./Either": { "ply": "./dist/Either.d.ply", "import": "./dist/Either.js" }
  }
}"#,
    )
    .unwrap();
    for file in ["Either.d.ply", "Either.js"] {
        fs::copy(lib.0.join("dist").join(file), dep.join("dist").join(file)).unwrap();
    }
    consumer.write(
        "src/Use.ply",
        "\
.use \"@demo/ho/Either\" map Either Left Right ;

..def bumpRight ( (Either Str Bool) -- (Either Str Bool) )
  [ [ false ] [ true ] if ] map
;
",
    );
    build(&consumer.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &consumer.0,
        "\
import { bumpRight } from \"./dist/Use.js\";
import { Left, Right } from \"@demo/ho/Either\";
const r = bumpRight(Right(true));
if (r.$$tag !== \"Right\" || r.value !== false) throw new Error(\"right\");
const l = bumpRight(Left(\"no\"));
if (l.$$tag !== \"Left\" || l.value !== \"no\") throw new Error(\"left\");
",
    );
}

#[test]
fn wildcard_and_selective_reexports_and_bare_wildcard_imports_work_end_to_end() {
    let temp = Temp::new("reexport-wildcard");
    temp.write(
        "package.json",
        &package_json(
            r#"
    "./Alpha": { "ply": "./dist/Alpha.d.ply", "import": "./dist/Alpha.js" },
    "./Beta": { "ply": "./dist/Beta.d.ply", "import": "./dist/Beta.js" },
    "./Barrel": { "ply": "./dist/Barrel.d.ply", "import": "./dist/Barrel.js" },
    "./Selective": { "ply": "./dist/Selective.d.ply", "import": "./dist/Selective.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
"#,
        ),
    );
    temp.write(
        "src/Alpha.ply",
        "\
..data Box a | Box a ;
..def unbox ( (Box a) -- a ) Box>> ;
..def unusedWord ( -- Num ) 99 ;
..class Eq a .eq ( a a -- Bool ) ;
.def eqNum ( Num Num -- Bool ) drop drop true ;
.impl Eq Num .eq eqNum ;
",
    );
    temp.write(
        "src/Beta.ply",
        "\
..def pair ( a -- a a ) dup ;
..val counter ( Num ) 7 ;
",
    );
    // Pure barrel module with `..use ... * ;` re-exports.
    temp.write(
        "src/Barrel.ply",
        "\
..use \"Alpha\" * ;
..use \"Beta\" * ;
",
    );
    // Selective re-export with rename + local word that uses a private import.
    temp.write(
        "src/Selective.ply",
        "\
.use \"Alpha\" Box ;
..use \"Alpha\" unbox .openBox ;
..use \"Beta\" pair ;

..def localWrap ( a -- (Box a) ) Box ;
",
    );
    // Consumer using wildcard import `.use "Barrel" * ;`.
    temp.write(
        "src/App.ply",
        "\
.use \"Barrel\" * ;
.use \"Selective\" openBox localWrap ;

..def run ( -- Num Bool )
  counter Box unbox
  pair eq
  counter swap
;

..def checkSelective ( -- Num )
  42 localWrap openBox
;
",
    );
    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));

    // Barrel interface preserves wildcard re-exports; App drops unusedWord from JS import.
    let barrel_iface = fs::read_to_string(temp.0.join("dist/Barrel.d.ply")).unwrap();
    assert!(barrel_iface.contains("..use \"Alpha\" * ;"), "{barrel_iface}");
    assert!(barrel_iface.contains("..use \"Beta\" * ;"), "{barrel_iface}");
    let app_js = fs::read_to_string(temp.0.join("dist/App.js")).unwrap();
    assert!(!app_js.contains("unusedWord"), "unused word leaked:\n{app_js}");

    node(
        &temp.0,
        "\
import { run, checkSelective } from \"./dist/App.js\";
const [n, ok] = run();
if (n !== 7 || ok !== true) throw new Error(`unexpected ${n} ${ok}`);
if (checkSelective() !== 42) throw new Error(\"selective\");
",
    );

    // `..use "Mod" * ;` BOTH binds into local scope AND re-exports in v3.
    let local_reexport = Temp::new("reexport-local-bind");
    local_reexport.write("package.json", &package_json(""));
    local_reexport.write("src/Alpha.ply", "..def answer ( -- Num ) 1 ;\n");
    local_reexport.write(
        "src/Both.ply",
        "..use \"Alpha\" * ;\n..def use ( -- Num ) answer ;\n",
    );
    build(&local_reexport.0).unwrap_or_else(|error| panic!("{}", error.render()));

    // Duplicate export collision between two `..use "Mod" * ;` re-exports.
    let collide = Temp::new("reexport-collide");
    collide.write("package.json", &package_json(""));
    collide.write("src/A.ply", "..def same ( -- Num ) 1 ;\n");
    collide.write("src/B.ply", "..def same ( -- Num ) 2 ;\n");
    collide.write("src/Both.ply", "..use \"A\" * ;\n..use \"B\" * ;\n");
    let err = build(&collide.0).unwrap_err();
    assert_eq!(err.code, "PL0053", "{}", err.render());

    // Duplicate export collision between local `..def same` and `..use "A" * ;`.
    let collide_local = Temp::new("reexport-collide-local");
    collide_local.write("package.json", &package_json(""));
    collide_local.write("src/A.ply", "..def same ( -- Num ) 1 ;\n");
    collide_local.write(
        "src/Both.ply",
        "..use \"A\" * ;\n..def same ( -- Num ) 2 ;\n",
    );
    let err = build(&collide_local.0).unwrap_err();
    assert_eq!(err.code, "PL0053", "{}", err.render());

    // `--exports --all` includes a pure `..use "Mod" * ;` barrel module.
    let barrel_pkg = Temp::new("reexport-exports-all");
    barrel_pkg.write("package.json", &package_json(""));
    barrel_pkg.write("src/A.ply", "..def one ( -- Num ) 1 ;\n");
    barrel_pkg.write("src/Barrel.ply", "..use \"A\" * ;\n");
    build_with(
        &barrel_pkg.0,
        &BuildFlags {
            exports: true,
            export_all: true,
            ..BuildFlags::default()
        },
    )
    .unwrap_or_else(|error| panic!("{}", error.render()));
    let pkg = fs::read_to_string(barrel_pkg.0.join("package.json")).unwrap();
    assert!(pkg.contains("\"./Barrel\""), "{pkg}");
}

#[test]
fn diagnostics_include_stack_dump_fields_hint_duplicate_package_and_stable_instance_names() {
    // 1. Stack dump on PL0061 (mid-word) and PL0064 (underflow).
    let diag = crate::check(
        &crate::parse(
            ".def f ( Num Str -- Num ) drop ;\n.def bad ( Str -- Num ) \"hi\" f ;\n",
            crate::ParseMode::Source,
        )
        .unwrap(),
    )
    .unwrap_err();
    assert_eq!(diag.code, "PL0061");
    assert!(
        diag.note
            .as_deref()
            .is_some_and(|n| n.contains("stack before term:") && n.contains("Str")),
        "expected stack dump note, got: {:?}",
        diag.note
    );

    let underflow = crate::check(
        &crate::parse(".def bad ( -- Num ) drop 1 ;\n", crate::ParseMode::Source).unwrap(),
    )
    .unwrap_err();
    assert_eq!(underflow.code, "PL0064");
    assert!(
        underflow
            .note
            .as_deref()
            .is_some_and(|n| n.contains("stack before term:")),
        "expected stack dump note, got: {:?}",
        underflow.note
    );

    // 2. Hint note on PL0132 (FieldsPrivate).
    let priv_pkg = Temp::new("fields-private-hint");
    priv_pkg.write("package.json", &package_json(""));
    priv_pkg.write(
        "src/User.ply",
        "..opaque User | MkUser .name Str .age Num ;\n..def make ( -- User ) \"Ada\" 42 MkUser ;\n",
    );
    priv_pkg.write(
        "src/App.ply",
        ".use \"User\" User make ;\n..def read ( -- Str ) make name>> ;\n",
    );
    let err = build(&priv_pkg.0).unwrap_err();
    assert_eq!(err.code, "PL0132", "{}", err.render());
    assert!(
        err.render().contains("hint: User is declared ..opaque"),
        "{}",
        err.render()
    );

    // 2b. Public ..data fields work through a type alias without importing the underlying record,
    // and qualified `.use "..." .C ;` works for both field access and `{ ... } C/Context` construction.
    let alias_pkg = Temp::new("alias-and-qualified-fields");
    alias_pkg.write("package.json", &package_json(""));
    alias_pkg.write(
        "src/Context.ply",
        "..data Context a .env Str .state a ;\n",
    );
    alias_pkg.write(
        "src/Session.ply",
        ".use \"Context\" Context ;\n..alias AppCtx = (Context Num) ;\n..def makeCtx ( -- AppCtx ) \"prod\" 7 Context ;\n",
    );
    alias_pkg.write(
        "src/Page.ply",
        ".use \"Session\" AppCtx makeCtx ;\n..def readEnv ( AppCtx -- Str ) env>> ;\n..def bump ( -- AppCtx ) makeCtx { \"stage\" .env 9 .state } >> ;\n",
    );
    alias_pkg.write(
        "src/Qual.ply",
        ".use \"Context\" .C ;\n..def buildAndRead ( -- Str ) { \"dev\" .env 1 .state } C/Context env>> ;\n",
    );
    build(&alias_pkg.0).expect("alias and qualified field access should build cleanly");

    // 3. Duplicate npm package detection (PL0151).
    let dup = Temp::new("duplicate-npm-pkg");
    dup.write(
        "package.json",
        "{\n  \"name\": \"app\",\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    dup.write(
        "node_modules/shared/package.json",
        "{\n  \"name\": \"shared\",\n  \"exports\": { \".\": { \"ply\": \"./dist/Shared.d.ply\", \"default\": \"./dist/Shared.js\" } },\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    dup.write(
        "node_modules/shared/dist/Shared.d.ply",
        ".language 3 ;\n..data Token | Token ;\n",
    );
    dup.write(
        "node_modules/shared/dist/Shared.js",
        "export const Token = { $$tag: \"Token\" };\n",
    );
    dup.write(
        "node_modules/dep/package.json",
        "{\n  \"name\": \"dep\",\n  \"exports\": { \".\": { \"ply\": \"./dist/Dep.d.ply\", \"default\": \"./dist/Dep.js\" } },\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    dup.write(
        "node_modules/dep/node_modules/shared/package.json",
        "{\n  \"name\": \"shared\",\n  \"exports\": { \".\": { \"ply\": \"./dist/Shared.d.ply\", \"default\": \"./dist/Shared.js\" } },\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
    );
    dup.write(
        "node_modules/dep/node_modules/shared/dist/Shared.d.ply",
        ".language 3 ;\n..data Token | Token ;\n",
    );
    dup.write(
        "node_modules/dep/node_modules/shared/dist/Shared.js",
        "export const Token = { $$tag: \"Token\" };\n",
    );
    dup.write(
        "node_modules/dep/dist/Dep.d.ply",
        ".language 3 ;\n.use \"shared\" Token ;\n..def make ( -- Token ) ;\n",
    );
    dup.write(
        "node_modules/dep/dist/Dep.js",
        "import { Token } from \"shared\";\nexport function make() { return Token; }\n",
    );
    dup.write(
        "src/Main.ply",
        ".use \"shared\" Token ;\n.use \"dep\" make ;\n..def run ( -- Token ) make ;\n",
    );
    let dup_err = build(&dup.0).unwrap_err();
    assert_eq!(dup_err.code, "PL0151", "{}", dup_err.render());
    assert!(dup_err.render().contains("duplicate package shared:"), "{}", dup_err.render());

    // 4. Deterministic inline instance method naming: inserting a probe above `.impl` does not change the exported JS name.
    let stable = Temp::new("stable-inst-name");
    stable.write("package.json", &package_json(""));
    stable.write(
        "src/Mod.ply",
        "\
..class Eq a .eq ( a a -- Bool ) ;
.test \"probe above\" < true > true ;
.impl Eq Bool
  .eq [ drop drop true ]
;
",
    );
    build(&stable.0).unwrap_or_else(|e| panic!("{}", e.render()));
    let js = fs::read_to_string(stable.0.join("dist/Mod.js")).unwrap();
    assert!(
        js.contains("export function ply_inst_Eq_Bool_eq("),
        "expected deterministic name, got:\n{js}"
    );
}

#[test]
fn editor_local_imports_require_exact_case() {
    let temp = Temp::new("editor-exact-case");
    temp.write("package.json", &package_json(""));
    temp.write(
        "src/Ui/Header.ply",
        "..def title ( -- Str ) \"ok\" ;\n",
    );
    let layout_path = temp.0.join("src/Ui/Layout.ply");

    // Exact casing succeeds in check_buffer, provider_file, and load_provider.
    let exact = ".use \"Ui/Header\" title ;\n..def view ( -- Str ) title ;\n";
    temp.write("src/Ui/Layout.ply", exact);
    check_buffer(&layout_path, exact).unwrap_or_else(|e| panic!("{}", e.message));
    assert!(provider_file(&layout_path, "Ui/Header").is_some());
    assert!(load_provider(&layout_path, "Ui/Header").is_some());

    // Directory casing mismatch fails with PL0092 and resolves to None.
    let bad_dir = ".use \"UI/Header\" title ;\n..def view ( -- Str ) title ;\n";
    let err = check_buffer(&layout_path, bad_dir).unwrap_err();
    assert_eq!(err.code, "PL0092", "{}", err.message);
    assert!(provider_file(&layout_path, "UI/Header").is_none());
    assert!(load_provider(&layout_path, "UI/Header").is_none());

    // File name casing mismatch fails with PL0092 and resolves to None.
    let bad_file = ".use \"Ui/header\" title ;\n..def view ( -- Str ) title ;\n";
    let err = check_buffer(&layout_path, bad_file).unwrap_err();
    assert_eq!(err.code, "PL0092", "{}", err.message);
    assert!(provider_file(&layout_path, "Ui/header").is_none());
    assert!(load_provider(&layout_path, "Ui/header").is_none());

    // Interface-only fallback (.d.ply) also requires exact casing.
    temp.write(
        "dist/Ui/OnlyIface.d.ply",
        ".language 3 ;\n..def label ( -- Str ) ;\n",
    );
    assert!(provider_file(&layout_path, "Ui/OnlyIface").is_some());
    assert!(provider_file(&layout_path, "UI/OnlyIface").is_none());
    assert!(provider_file(&layout_path, "Ui/onlyiface").is_none());
}

#[test]
fn qualified_regular_word_sharing_name_with_class_method_uses_its_own_constraint() {
    let temp = Temp::new("qualified-word-vs-method");
    temp.write(
        "package.json",
        r#"{"name":"app","version":"0.1.0","type":"module","ply":{"language":3}}"#,
    );
    temp.write(
        "src/Alt.ply",
        r#"
..class Alt f
  .alt ( a. (f a) (f a) -- (f a) )
;
"#,
    );
    temp.write(
        "src/Attr.ply",
        r#"
..class HasAttr a
  .attr ( a Str Str -- a )
;

..def alt ( a. HasAttr a => a Str -- a )
  "alt" swap attr
;
"#,
    );
    temp.write(
        "src/Main.ply",
        r#"
.use "Alt" Alt ;
.use "Attr" HasAttr attr ;
.use "Attr" .A ;

..data Tag .name Str .value Str ;

.def setTag ( Tag Str Str -- Tag )
  [ drop ] dip2 Tag
;

.impl HasAttr Tag
  .attr setTag
;

..def makeAlt ( Tag Str -- Tag )
  [ A/alt ] call
;
"#,
    );

    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &temp.0,
        r#"
import { Tag, makeAlt } from "./dist/Main.js";
const t = makeAlt(Tag("src", "x.png"), "Hero");
if (t.name !== "alt" || t.value !== "Hero") throw new Error(JSON.stringify(t));
"#,
    );
}

#[test]
fn qualified_provider_aliases_do_not_require_consumer_reimport_and_run_under_node() {
    let temp = Temp::new("qualified-provider-aliases");
    temp.write(
        "package.json",
        r#"{"name":"app","version":"0.1.0","type":"module","ply":{"language":3}}"#,
    );
    temp.write(
        "src/Reactive.ply",
        r#"
..data Stream a | MkStream a ;

..class Showable a
  .render ( a -- Str ) ;

..class Mappable f
  .fmap ( (f a) ( a -- b ) -- (f b) ) ;

.impl Mappable Stream
  .fmap [ swap MkStream>> swap call MkStream ] ;
"#,
    );
    temp.write(
        "src/Model.ply",
        r#"
.use "Reactive" .R ;

..alias StrStream = ( R/Stream Str ) ;

..data Label | MkLabel Str ;

.impl R/Showable Label
  .render [ MkLabel>> ] ;

..def mkStream ( Str -- ( R/Stream Str ) ) R/MkStream ;
..def readStream ( StrStream -- Str ) R/MkStream>> ;
..def mkLabel ( Str -- Label ) MkLabel ;
"#,
    );
    // Consumer imports ONLY from Model and Reactive's methods — never declares `.R` or imports `Stream` / `Showable`.
    temp.write(
        "src/Main.ply",
        r#"
.use "Reactive" fmap render ;
.use "Model" StrStream mkStream readStream mkLabel ;

..def bumpAndShow ( Str -- Str )
  mkStream [ drop "ok" ] fmap readStream
  mkLabel render ;
"#,
    );

    build(&temp.0).unwrap_or_else(|error| panic!("{}", error.render()));
    node(
        &temp.0,
        r#"
import { bumpAndShow } from "./dist/Main.js";
const got = bumpAndShow("hello");
if (got !== "ok") throw new Error("expected ok, got " + JSON.stringify(got));
"#,
    );
}

fn node(dir: &std::path::Path, script: &str) {
    let path = dir.join("_check.mjs");
    fs::write(&path, script).unwrap();
    let output = Command::new("node")
        .arg(&path)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
