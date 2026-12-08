module

public import Silmaril.Formats.Compression.Lossless.Institution.Thms

/-! # Institutions of named lawful families

Imported separately from the `Compression.Lossless` root because it depends on
`Silmaril.Logic.Institution`. It provides `Inst.inst α`, the institution of
named lawful families with equations between `(name, bytes)` terms, and
`Inst.nullInst`, the byte specialization with a null name read as the literal
identity. -/
