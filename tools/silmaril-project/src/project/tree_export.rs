//! Selection for project exports and late attachment on the Explorer release runner.
use super::{
    schema::{self, Database},
    sql,
};
use miette::{IntoDiagnostic, Result, bail};
use rusqlite::{Connection, OpenFlags, OptionalExtension};
use std::path::Path;

#[derive(clap::Args, Copy, Clone, Default)]
pub struct Options {
    /// Require the tracked worktree tables (included by default where available)
    #[arg(long, conflicts_with = "no_source_tree")]
    source_tree: bool,
    /// Omit source names and hashes, and skip the Git scan
    #[arg(long)]
    no_source_tree: bool,
}

impl Options {
    pub fn explicit(self) -> bool {
        self.source_tree || self.no_source_tree
    }

    // A supplied database selects the layout, never the expected rows.
    pub fn supplied(self, present: bool) -> Result<Self> {
        if self.explicit() && self.source_tree != present {
            bail!("--sqlite source tree layout differs from the requested layout");
        }
        Ok(Self {
            source_tree: present,
            no_source_tree: !present,
        })
    }

    pub fn append(self, db: &mut Database, dir: &Path, outputs: &[&Path]) -> Result<()> {
        if self.no_source_tree {
            return Ok(());
        }
        #[cfg(unix)]
        if super::source_tree::append(db, dir, outputs)? {
            return Ok(());
        }
        #[cfg(not(unix))]
        let _ = (db, dir, outputs);
        if self.source_tree {
            bail!("--source-tree requires Unix and indexed paths in a Git worktree");
        }
        eprintln!("source tree omitted (requires Unix and indexed paths in a Git worktree)");
        Ok(())
    }
}

/// Reject partial tables, views and unexpected columns, including on CAS inputs.
pub fn present(conn: &Connection) -> Result<bool> {
    let layout = schema::source_tree::tables();
    let mut count = 0;
    for t in &layout {
        let ddl: Option<String> = conn
            .query_row(
                "SELECT sql FROM sqlite_schema WHERE name = ? COLLATE NOCASE",
                [t.name],
                |r| r.get(0),
            )
            .optional()
            .into_diagnostic()?;
        if let Some(ddl) = ddl {
            if ddl != sql::ddl(t).trim_end_matches(';') {
                bail!("unexpected source tree schema for {}", t.name);
            }
            count += 1;
        }
    }
    if count != 0 && count != layout.len() {
        bail!("incomplete source tree tables");
    }
    Ok(count > 0)
}

/// The release worker need not have a complete Git checkout. On the runner, add only
/// these four tables in one transaction, preserving the project and corpus tables.
pub fn attach(dir: &Path, db: &Path) -> Result<()> {
    let mut conn = Connection::open_with_flags(dir.join(db), OpenFlags::SQLITE_OPEN_READ_WRITE)
        .into_diagnostic()?;
    conn.execute_batch("PRAGMA trusted_schema = OFF")
        .into_diagnostic()?;
    let tx = conn.transaction().into_diagnostic()?;
    let schema: String = tx
        .query_row("SELECT value FROM meta WHERE key='schema'", [], |r| {
            r.get(0)
        })
        .into_diagnostic()?;
    let mode: String = tx
        .query_row("PRAGMA journal_mode", [], |r| r.get(0))
        .into_diagnostic()?;
    if schema != schema::DB_SCHEMA || mode != "delete" || present(&tx)? {
        bail!("expected a standalone project database without source tree tables");
    }
    let mut tree = Database::default();
    Options {
        source_tree: true,
        no_source_tree: false,
    }
    .append(&mut tree, dir, &[db])?;
    sql::write_tree(&tx, tree)?;
    tx.commit().into_diagnostic()
}
