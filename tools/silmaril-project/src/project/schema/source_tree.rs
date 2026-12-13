//! Tracked worktree metadata for project SQLite and CAS projections.

use super::*;

table! {
    Root = "source_tree", key("selection_policy") {
        selection_policy: String = "TEXT NOT NULL",
        encoding_profile: String = "TEXT NOT NULL",
        git_format: String = "TEXT NOT NULL",
        root_cid: String = "TEXT NOT NULL",
    }
}

table! {
    Directory = "source_directories", key("cid") {
        cid: String = "TEXT NOT NULL",
        git_oid: String = "TEXT NOT NULL",
    }
}

table! {
    Blob = "source_blobs", key("cid") {
        cid: String = "TEXT NOT NULL",
        git_oid: String = "TEXT NOT NULL",
        size: u64 = "INTEGER NOT NULL",
    }
}

table! {
    Entry = "source_entries", key("parent_cid", "name") {
        parent_cid: String = "TEXT NOT NULL",
        name: String = "TEXT NOT NULL",
        mode: String = "TEXT NOT NULL",
        child_cid: String = "TEXT NOT NULL",
    }
}

pub fn tables() -> [TableInfo; 4] {
    [
        info::<Root>(),
        info::<Directory>(),
        info::<Blob>(),
        info::<Entry>(),
    ]
}
