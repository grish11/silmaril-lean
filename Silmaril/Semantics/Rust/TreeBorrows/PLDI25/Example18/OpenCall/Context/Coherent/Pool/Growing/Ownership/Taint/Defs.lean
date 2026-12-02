module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Iris Iris.BI

/-- The frozen `disabled_tag` on an issued numeric tag. The block may be
absent, the tag may be absent from a present block, or an inclusive
ancestor may be disabled in practice at this byte. -/
def Disabled (s : Sparse.State) (tag : Sparse.NumericTag) (loc : Location) : Prop :=
  tag < s.nextTag ∧ match s.blocks loc.1 with
  | none => True
  | some tree =>
    let infos := tree.map Sparse.Item.info
    infos.any (fun info => info.tag == tag) = false ∨
      ∃ witness, ProtectedWrite.DisabledInPractice s.calls
        (tree.map (Sparse.Item.project loc.2)) (Sparse.tagPath infos tag) witness

attribute [local instance] lexOrd

abbrev Key := Sparse.NumericTag × Location
abbrev Keys (V : Type) := Std.ExtTreeMap Key V compare
abbrev Table := Keys Unit


abbrev Resource (GF : BundledGFunctors) := GhostMapG GF Key Unit Keys

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

def Authority (name : GName) (table : Table) : IProp GF :=
  ghost_map_auth name (.own 1) table

/-- Persistent source token for an issued tag at a specific signed offset. -/
def Token (name : GName) (tag : Sparse.NumericTag) (loc : Location) : IProp GF :=
  ghost_map_elem (H := Keys) name .discard (tag, loc) ()

instance (name : GName) (tag : Sparse.NumericTag) (loc : Location) :
    Persistent (Token (GF := GF) name tag loc) := by
  unfold Token
  infer_instance

/-- Source-only frozen interpretation, with an accessible persistent token
and physical evidence for each registered tag/location pair. -/
def InterpAt (name : GName) (table : Table) (source : Sparse.State) : IProp GF :=
  iprop(Authority name table ∗
    (∀ key : Key, ⌜Iris.Std.get? table key = some ()⌝ -∗
      Token name key.1 key.2 ∗ ⌜Disabled source key.1 key.2⌝))

def Interp (name : GName) (source : Sparse.State) : IProp GF :=
  iprop(∃ table : Table, InterpAt name table source)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
