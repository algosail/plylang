use crate::codes::{error_url, Error};
use crate::span::{line_col, Span};

/// A jump from a diagnostic to the file that caused it.
/// `plylang check` does not print it. The language server does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Related {
    pub path: String,
    pub span: Span,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    /// `PL0001`. Taken from the [`Error`] that produced [`Self::message`].
    pub code: &'static str,
    pub message: String,
    /// Optional contextual detail (e.g. stack contents or hint) shown below the message.
    pub note: Option<String>,
    /// The file that explains this diagnostic. Absent for an error written here.
    pub related: Option<Related>,
}

impl Diagnostic {
    pub fn new(span: Span, error: Error) -> Self {
        Self {
            span,
            code: error.code(),
            message: error.message(),
            note: None,
            related: None,
        }
    }

    /// A diagnostic whose sentence was already formatted from an [`Error`].
    pub fn with_code(span: Span, code: &'static str, message: impl Into<String>) -> Self {
        Self {
            span,
            code,
            message: message.into(),
            note: None,
            related: None,
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.note = Some(note.into());
        self
    }

    pub fn relate(mut self, related: Related) -> Self {
        self.related = Some(related);
        self
    }

    /// `PLxxxx: message`, optional note, and the link to that section of `docs/Errors.md`.
    pub fn reported(&self) -> String {
        match &self.note {
            Some(note) => format!("{}: {}\n  {note}\n{}", self.code, self.message, self.url()),
            None => format!("{}: {}\n{}", self.code, self.message, self.url()),
        }
    }

    pub fn url(&self) -> String {
        error_url(self.code)
    }

    pub fn render(&self, filename: &str, source: &str) -> String {
        let (line, col) = line_col(source, self.span.start);
        format!("{filename}:{line}:{col}: error: {}", self.reported())
    }
}

/// An editor note. `plylang check` does not fail on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hint {
    pub span: Span,
    pub message: String,
    /// The file that explains this note.
    pub related: Option<Related>,
    /// The editor fades this span. A module that does not check is not unused.
    pub unnecessary: bool,
}
