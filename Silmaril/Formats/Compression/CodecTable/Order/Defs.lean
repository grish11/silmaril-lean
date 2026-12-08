module

public import Silmaril.Formats.Compression.CodecTable.Defs
public import Mathlib.Order.WithBot
public import Mathlib.Order.CompleteLattice.Basic

/-! # The order layer of codec tables

Three ordered structures, kept distinct:

- **Extensions.** `Extension = List UInt8 → List UInt8 → Prop` is Mathlib's
  pointwise complete lattice into `Prop`. `Extension.le`, `union`, `inter` and
  `empty` are `≤`, `⊔`, `⊓` and `⊥` (`Thms`).
- **Families on a fixed name set.** `Family S = S → Extension` is the pointwise
  lattice. Every name is present.
- **Partial maps on an ambient name type.** `PMap K = K → WithBot Extension`.
  `WithBot Extension` is `Option Extension`, ordered with `none = ⊥` strictly
  below `some ⊥` (missing below present-but-empty), and the pointwise lattice
  gives meet and join. A finite `Table K` reads as a partial map
  (`Table.toPMap`). Table inclusion, `join` and `meet` are the pointwise order,
  `⊔` and `⊓`, over the union and intersection of supports. Finite tables have
  no top when `K` is infinite (`Thms.no_top`).

The fixed-support fiber embeds into tables. `register emb elems F` binds every
name of a finite `S`, listed by `elems`, along an injective `emb : S → K`,
including names whose extension is `⊥`.

**Bottom fill.** `fill P` reads a missing name as `⊥`, so it identifies `none`
with `some ⊥`. `fullyPresent t` binds every name and `pruneBottom t` drops the
names whose extension is `⊥`. On arbitrary partial maps,
`fill ⊣ fullyPresent` and `pruneBottom ⊣ fill` are Galois connections. For
finite tables, `Table.pruneBottom` restricts the total side to maps with a
finite nonbottom support. `fullyPresent` of a total map is generally not
finite. -/

@[expose] public section

namespace Silmaril.Formats.Compression.CodecTable

/-- Extensions indexed by a fixed name set; every name present. -/
abbrev Family (S : Type) := S → Extension

/-- Partial maps from ambient names to extensions; `⊥ = none` is missing. -/
abbrev PMap (K : Type) := K → WithBot Extension

variable {K : Type}

/-- A finite table as a partial map. -/
def Table.toPMap (t : Table K) : PMap K := t.bindings

/-- Bottom fill: missing names read as the empty extension. -/
def fill (P : PMap K) : Family K := fun k => (P k).getD ⊥

/-- Bind every name to its extension, including `⊥`. -/
def fullyPresent (t : Family K) : PMap K := fun k => (t k : WithBot Extension)

open Classical in
/-- Drop names whose extension is `⊥`. -/
noncomputable def pruneBottom (t : Family K) : PMap K :=
  fun k => if t k = ⊥ then ⊥ else (t k : WithBot Extension)

/-- A total map whose nonbottom names lie in `support`. -/
def FiniteNonbottom (t : Family K) (support : List K) : Prop := ∀ k, t k ≠ ⊥ → k ∈ support

open Classical in
/-- `pruneBottom` as a finite table, for a total map with finite nonbottom support. -/
noncomputable def Table.pruneBottom (t : Family K) (support : List K)
    (finite : FiniteNonbottom t support) : Table K where
  bindings := CodecTable.pruneBottom t
  support := support
  supported k h := by
    unfold CodecTable.pruneBottom at h
    by_cases bottom : t k = ⊥
    · simp [bottom] at h
      exact absurd h (by decide)
    · exact finite k bottom

/-- Register every name of a finite `S` (listed by `elems`) along `emb`. -/
def register {S : Type} [DecidableEq K] (emb : S → K) (elems : List S) (F : Family S) : Table K where
  bindings k :=
    match elems.find? (fun s => emb s == k) with
    | some s => some (F s)
    | none => none
  support := elems.map emb
  supported k h := by
    split at h
    · rename_i s found
      have := List.find?_some found
      have mem := List.mem_of_find?_eq_some found
      simp at this
      exact List.mem_map.mpr ⟨s, mem, this⟩
    · simp at h

end Silmaril.Formats.Compression.CodecTable
