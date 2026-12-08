module

public import Silmaril.Formats.Compression.CodecTable.Order.Defs

/-! # Lawful (lossless) extensions and relational implementation validity

An `Extension` relates stored bytes to plain bytes. Extensions form a complete
lattice under inclusion (`CodecTable.Order`). That lattice is the **relation**
layer; it says nothing about losslessness.

An extension is **lawful** when it is right-unique from stored to plain: two
plaintexts admitted by the same stored bytes are equal. One plaintext may have
many stored forms. Lawfulness is not closed under the relation lattice:

- Meets are lawful as soon as one argument is. An arbitrary meet is lawful if
  some member is, so the set must be nonempty. The empty meet is `⊤`, which is
  not lawful (`Thms.top_not_lawful`).
- A join of lawful extensions is lawful exactly when they are **compatible**:
  no stored bytes admitted by both denote different plaintexts. Conflicting
  extensions have no lawful upper bound at all, so lawful extensions under
  inclusion do not form a lattice.
- Below a fixed lawful base `B`, every extension is lawful, and the interval
  `Set.Iic B` is a genuine complete lattice of lawful extensions.

The partial↔total bottom-fill adjunctions use only the order and `⊥`, which is
lawful, so they need no joins of lawful extensions.

**Implementations** are relations, possibly nondeterministic, from inputs to
`Except` outcomes. Soundness constrains only successful outcomes:

- a decoder is sound for `e` when every `.ok plain` it may return for `stored`
  lies in the decode fibre, `e stored plain`;
- an encoder is sound when every `.ok stored` it may return for `plain` lies in
  the encode fibre, `e stored plain`.

Errors are unconstrained. Determinism, progress, completeness and round trip
are separate, stronger claims. `ofFunction` and `ofWhole` adapt deterministic
functions. -/

@[expose] public section

namespace Silmaril.Formats.Compression.CodecTable

namespace Extension

/-- Right-unique from stored to plain: losslessness of the denotation. -/
def Lawful (e : Extension) : Prop :=
  ∀ stored plain plain', e stored plain → e stored plain' → plain = plain'

/-- No stored bytes admitted by both denote different plaintexts. -/
def Compatible (e f : Extension) : Prop :=
  ∀ stored plain plain', e stored plain → f stored plain' → plain = plain'

end Extension

/-- A possibly nondeterministic implementation: the outcomes it may produce for an input. -/
abbrev Impl (ε : Type) := List UInt8 → Except ε (List UInt8) → Prop

namespace Impl

variable {ε : Type}

/-- A decoder's successful results lie in the decode fibre of the stored bytes. -/
def DecodeSound (decode : Impl ε) (e : Extension) : Prop :=
  ∀ stored plain, decode stored (.ok plain) → e stored plain

/-- An encoder's successful results lie in the encode fibre of the plaintext. -/
def EncodeSound (encode : Impl ε) (e : Extension) : Prop :=
  ∀ plain stored, encode plain (.ok stored) → e stored plain

/-- Every admitted pair is a possible successful decoder result. -/
def DecodeComplete (decode : Impl ε) (e : Extension) : Prop :=
  ∀ stored plain, e stored plain → decode stored (.ok plain)

/-- At most one outcome per input. -/
def Deterministic (impl : Impl ε) : Prop :=
  ∀ input o o', impl input o → impl input o' → o = o'

/-- At least one outcome per input. -/
def Progress (impl : Impl ε) : Prop := ∀ input, ∃ o, impl input o

/-- Decoding any successful encoding may succeed with the original plaintext. -/
def RoundTrip (encode decode : Impl ε) : Prop :=
  ∀ plain stored, encode plain (.ok stored) → decode stored (.ok plain)

/-- A deterministic implementation from a function. -/
def ofFunction (f : List UInt8 → Except ε (List UInt8)) : Impl ε := fun input o => f input = o

/-- A deterministic decoder from a `Checker` (`none` read as the unit error). -/
def ofWhole (run : Checker) : Impl Unit := fun input o =>
  match run input with
  | some out => o = .ok out
  | none => o = .error ()

end Impl

/-- Every bound extension of the table is lawful. -/
def Table.Lawful {Id : Type} (t : Table Id) : Prop :=
  ∀ id e, t.lookup id = some e → e.Lawful

end Silmaril.Formats.Compression.CodecTable
