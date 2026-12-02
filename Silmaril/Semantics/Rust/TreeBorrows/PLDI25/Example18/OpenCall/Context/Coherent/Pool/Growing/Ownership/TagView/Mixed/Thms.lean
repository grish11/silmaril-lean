module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Store

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open OpenCall (Program seq)
open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

section Physical

variable {program : Program} {s s' : Sparse.State} {loc : Location}
variable {tag : Sparse.NumericTag} {stored : Int} {tail : Source.Expr} {out : Thread}
variable {old : Sparse.Scalar}

/-- Invert the physical store and restore the live protected writer and its active shape. -/
theorem active_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : ActiveControl s loc tag old) : ActiveControl s' loc tag (.integer stored) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.active_after_store actual control

/-- Restore the physical local root and the newly written scalar. -/
theorem local_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : LocalRootControl s loc tag old) : LocalRootControl s' loc tag (.integer stored) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.local_after_store actual control

end Physical

variable {tags : Table} {ms mt : HeapView.Map} {t s s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag} {old : Sparse.Scalar} {stored : Int}
variable {kind : Kind} {program : Program} {tail : Source.Expr} {out : Thread}

/-- All distinct tag/block keys retain their exact source lookup. -/
theorem untouched {key : HeapView.Key} (apart : (tag, loc.1) ≠ key) :
    get? (writeByte ms tag loc (.integer stored)) key = get? ms key :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.untouched apart

/-- Restore the mixed physical interpretation with one source entry replaced. -/
theorem restore (held : Interpretation tags mt ms t s)
    (separated : PrivateSeparated tags ms tag loc.1)
    (writer : get? tags tag = some kind) (writable : kind = .localTag ∨ kind = .active)
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    Interpretation tags mt (writeByte ms tag loc (.integer stored)) t s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.restore held separated writer writable selected actual

/-- Every represented public item at the written byte is initialized Disabled afterward. -/
theorem alias_disabled {other : Sparse.NumericTag} {value : Sparse.Scalar} {tree : Sparse.Tree}
    {item : Sparse.Item} (held : Interpretation tags mt ms t s)
    (publicKind : get? tags other = some .publicTag) (byte : viewByte ms other loc = some value)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (atBlock : s'.blocks loc.1 = some tree) (member : item ∈ tree) (tagAt : item.info.tag = other) :
    item.effective loc.2 = ⟨.initialized, .disabled⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.alias_disabled held publicKind byte actual atBlock member tagAt

section Iris

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]
variable {tagName targetName sourceName : GName}

local bi (IProp GF)

/-- With one source authority, consume the old selected full fragment, write its new content, and retain the tag, target view, and any compatible Iris frame. -/
theorem store
    (separated : PrivateSeparated tags ms tag loc.1) (writable : kind = .localTag ∨ kind = .active)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (frame : IProp GF) :
    ⊢ Views tagName targetName sourceName tags mt ms t s ∗ Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 old) ∗ frame ==∗
      Views tagName targetName sourceName tags mt (writeByte ms tag loc (.integer stored)) t s' ∗
        Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer stored)) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.store separated writable actual frame

end Iris

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
