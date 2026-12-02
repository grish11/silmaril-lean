module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Resource

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq)
open Iris Iris.BI Iris.Std.PartialMap Iris.Std.LawfulPartialMap

attribute [local instance] lexOrd

/-- A positive one-byte copy through an issued disabled tag fails on the actual
source state, even when the byte still exists in the heap. -/
theorem copy_none {s : Sparse.State} {tag : Sparse.NumericTag} {loc : Location}
    (disabled : Disabled s tag loc) : s.copy ⟨loc, tag, 1⟩ = none :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.copy_none disabled

/-- A missing allocation in a valid sparse state has no physical byte at any offset. -/
theorem heap_none_of_block_none {s : Sparse.State} {loc : Location}
    (valid : s.Valid) (missing : s.blocks loc.1 = none) : s.heap loc = none :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.heap_none_of_block_none valid missing

/-- The literal store preserves all outstanding disabled evidence, including
a pseudo-disabled ancestor on the written byte. -/
theorem preserve_store {s s' : Sparse.State} {program : OpenCall.Program} {loc watched : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (disabled : Disabled s tag watched) : Disabled s' tag watched :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.preserve_store actual disabled

/-- A successful foreign store genuinely disables the selected non-IM alias
at the written byte. The old numeric lookup fixes the alias path. -/
theorem disabled_by_store {s s' : Sparse.State} {program : OpenCall.Program} {loc : Location}
    {via tag : Sparse.NumericTag} {value : Int} {tail : Source.Expr} {out : Thread}
    {tree : Sparse.Tree} {writer alias : Sparse.Item}
    (actual : Activation.Step program s
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s')
    (before : s.blocks loc.1 = some tree)
    (writerAt : tree.find? (fun i => i.info.tag == via) = some writer)
    (aliasAt : tree.find? (fun i => i.info.tag == tag) = some alias)
    (foreign : (accessRelation alias.info.path writer.info.path).isLocal = false)
    (nonIM : (alias.effective loc.2).permission ≠ .reservedIM)
    (issued : tag < s.nextTag) : Disabled s' tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.disabled_by_store actual before writerAt aliasAt foreign nonIM issued

/-- Real deallocation preserves all previously issued taint. On its block
the absent-allocation branch replaces any prior witness. -/
theorem preserve_free {s s' : Sparse.State} {loc watched : Location} {via tag : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨loc, via, 1⟩)) s (.val [.poison]) s' [])
    (disabled : Disabled s tag watched) : Disabled s' tag watched :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.preserve_free actual disabled

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {table : Table} {source next : Sparse.State}
variable {tag : Sparse.NumericTag} {loc : Location}
local bi (IProp GF)

/-- Allocate the empty source taint authority. -/
theorem init (source : Sparse.State) :
    ⊢ |==> ∃ name : GName, InterpAt (GF := GF) name ∅ source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.init source

/-- Look up the token using source authority, retaining both resources. -/
theorem lookup :
    ⊢ InterpAt (GF := GF) name table source ∗ Token name tag loc -∗
      ⌜Disabled source tag loc⌝ ∗ InterpAt name table source ∗ Token name tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.lookup

/-- The persistent token rules out a successful one-byte copy in the actual source. -/
theorem token_sound :
    ⊢ InterpAt (GF := GF) name table source ∗ Token name tag loc -∗
      ⌜source.copy ⟨loc, tag, 1⟩ = none⌝ ∗ InterpAt name table source ∗ Token name tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.token_sound

/-- Insert established physical evidence, or reuse the persistent token
if the pair was already registered. -/
theorem insert (disabled : Disabled source tag loc) (frame : IProp GF) :
    ⊢ InterpAt (GF := GF) name table source ∗ frame ==∗
      Interp name source ∗ Token name tag loc ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.insert disabled frame

/-- Transport the source authority through a successful literal store. -/
theorem store {program : OpenCall.Program} {whereWritten : Location} {via : Sparse.NumericTag}
    {value : Int} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program source
      (seq (.write (.place ⟨whereWritten, via, 1⟩) (.val [.integer value])) tail) out next) :
    Interp (GF := GF) name source ⊢ Interp name next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.store actual

/-- Register a newly disabled alias from a physical source write, leaving
earlier entries and unrelated Iris resources framed. -/
theorem register_store {program : OpenCall.Program} {via : Sparse.NumericTag}
    {value : Int} {tail : Source.Expr} {out : Thread}
    {tree : Sparse.Tree} {writer alias : Sparse.Item}
    (actual : Activation.Step program source
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out next)
    (before : source.blocks loc.1 = some tree)
    (writerAt : tree.find? (fun i => i.info.tag == via) = some writer)
    (aliasAt : tree.find? (fun i => i.info.tag == tag) = some alias)
    (foreign : (accessRelation alias.info.path writer.info.path).isLocal = false)
    (nonIM : (alias.effective loc.2).permission ≠ .reservedIM)
    (issued : tag < source.nextTag) (frame : IProp GF) :
    ⊢ Interp (GF := GF) name source ∗ frame ==∗
      Interp name next ∗ Token name tag loc ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.register_store actual before writerAt aliasAt foreign nonIM issued frame

/-- A physical free transports source taint, even when it removes the
allocation containing the original disabled witness. -/
theorem free {whereFreed : Location} {via : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨whereFreed, via, 1⟩)) source (.val [.poison]) next []) :
    Interp (GF := GF) name source ⊢ Interp name next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.free actual

/-- Read soundness for the existential interpretation used in a source world. -/
theorem sound :
    ⊢ Interp (GF := GF) name source ∗ Token name tag loc -∗
      ⌜source.copy ⟨loc, tag, 1⟩ = none⌝ ∗ Interp name source ∗ Token name tag loc :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.sound

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
