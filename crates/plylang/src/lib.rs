mod anf;
pub mod ast;
mod build;
pub mod builtin;
mod bundle;
mod check;
mod codes;
mod diagnostic;
mod docs;
pub mod examples;
pub mod lexer;
mod parser;
mod paths;
pub mod span;
pub mod surface;
mod test_run;
pub mod token;

pub const LANGUAGE_VERSION: u32 = 3;

pub use ast::Module;
pub use build::{
    available_import_paths, buffer_notes, buffer_notes_editor, buffer_notes_editor_cached,
    buffer_notes_editor_with, buffer_notes_open, build, build_exports, build_watch, build_with,
    check_buffer, check_package, compile, compile_with, javascript_file, load_provider,
    load_surface, provider_file, read_module, stack_sites, BufferNotes, BuildError, BuildFlags,
    CompileFlags, EditorCache, OpenFault, OpenText,
};
pub use check::{check, javascript, KnownModule, ResolvedImport, StackAt};
pub use codes::Error;
pub use diagnostic::{Diagnostic, Hint, Related};
pub use docs::{write_docs, write_docs_with};
pub use parser::{is_lower, is_upper, parse, parse_recovering};
pub use paths::{mode_from_path, module_name_from_path, ParseMode};
pub use span::{byte_offset, utf16_position};
pub use test_run::test_package;
