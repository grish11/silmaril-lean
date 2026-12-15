//! Imported Lean registrations. Names are unique within the selected environment.
use super::*;
use serde::Deserialize;

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClassIndex {
    pub classes: Vec<LeanClass>,
    pub instances: Vec<LeanInstance>,
    pub registrations: Vec<LeanRegistration>,
}

table! {
    LeanClass = "lean_classes", key("decl") {
        decl: String = "TEXT NOT NULL",
        module: String = "TEXT NOT NULL",
    }
}

table! {
    LeanInstance = "lean_instances", key("decl"), unique("class_decl", "decl") {
        decl: String = "TEXT NOT NULL",
        module: String = "TEXT NOT NULL",
        class_decl: String = "TEXT NOT NULL REFERENCES lean_classes(decl)",
    }
}

table! {
    LeanRegistration = "lean_instance_registrations",
    key("decl", "registration_module", "kind", "scope", "priority") {
        decl: String = "TEXT NOT NULL REFERENCES lean_instances(decl)",
        registration_module: String = "TEXT NOT NULL",
        kind: String = "TEXT NOT NULL CHECK(kind IN ('global', 'scoped', 'default'))",
        scope: String = "TEXT NOT NULL CHECK((kind = 'scoped') = (scope <> ''))",
        priority: i64 = "INTEGER NOT NULL CHECK(priority >= 0)",
    }
}

pub fn tables() -> [TableInfo; 3] {
    [
        info::<LeanClass>(),
        info::<LeanInstance>(),
        info::<LeanRegistration>(),
    ]
}
