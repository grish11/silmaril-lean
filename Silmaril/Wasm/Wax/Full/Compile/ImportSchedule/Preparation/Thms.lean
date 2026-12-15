module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Defs
public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.References
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Exports
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Preparation.Compose

public section

/-! # Preparing the two lowerings of a named WAX import block

The field walker emits the prefixes below. The resolver sees the same ordered
declarations even if reference declaration extends or adds an element segment.
Use `resolve_private` for a common private suffix. Whole-module WAX lowering
must still supply this suffix, including any synthesized fields.

Preparation compares raw reference keys. An inline export of a named function
and its compact siblings both declare `.id binding`, even with multiple aliases.
A numeric key stays numeric. Only later, in the resolver, do symbolic lookups
use the full environment. `Bound` supplies exactly the exported lookups there.
-/

namespace Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation

open Target

/-- The production field walker appends exactly one of these prefixes.
A compact group needs the effective flag and at least two declarations.
The environment is preserved. Provenance may differ. -/
theorem lower_block (C : Lower.FieldCtx) (st : Lower.FieldState) (loc : Loc)
    (md : Located (List UInt8)) (ds : List (Located ImportDecl)) (host : String)
    (rs : List Item) (hh : Lower.wasmName "an import module name" md.desc = .ok host)
    (hr : List.Forall₂ (Decoded C.info.remap) ds rs) :
    ∃ st', Lower.lowerFields C [⟨.importGroup md ds, loc⟩] st = .ok st' ∧
      st'.env = st.env ∧ st'.out = st.out ++
        (if C.opts.compactImports && ds.length ≥ 2 then compact host rs else ordinary host rs) :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.lower_block C st loc md ds host rs hh hr

/-- Both representations retain all import slots and their hosts. -/
theorem layout_group (host : String) (rs : List Item) :
    layout (ordinary host rs) = layout (compact host rs) :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.layout_group host rs

/-- A successful sugar check transfers across the block. Both prepared
modules share the same suffix, which stays private if it was private initially.
This requires neither successful resolution nor uniqueness of any binding. -/
theorem prepare_group (host : String) (rs : List Item) (fs : List Text.ModuleField)
    (name : Option String) (a b : Resolve.Options) (hd : a.declareRefs = b.declareRefs)
    (u : Text.Module)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ fs⟩ = .ok u) :
    ∃ v tail, SugarExpand.expandChecked ⟨name, compact host rs ++ fs⟩ = .ok v ∧
      (Resolve.prepared a u).fields = ordinary host rs ++ tail ∧
      (Resolve.prepared b v).fields = compact host rs ++ tail ∧
      (layout fs = fs → layout tail = tail) :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.prepare_group host rs fs name a b hd u hx

/-- The prepared layouts and the entire ordered binding environments agree.
This covers every namespace and preserves ambiguous and missing lookups. -/
theorem prepared_layout {host : String} {rs : List Item} {fs : List Text.ModuleField}
    {name : Option String} {a b : Resolve.Options} {u : Text.Module}
    (hd : a.declareRefs = b.declareRefs)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ fs⟩ = .ok u) :
    ∃ v, SugarExpand.expandChecked ⟨name, compact host rs ++ fs⟩ = .ok v ∧
      layout (Resolve.prepared a u).fields = layout (Resolve.prepared b v).fields ∧
      Resolve.spaces (Resolve.prepared a u).fields = Resolve.spaces (Resolve.prepared b v).fields := by
  obtain ⟨v, tail, hy, ha, hb, _⟩ := prepare_group host rs fs name a b hd u hx
  have same := layout_context (layout_group host rs) [] tail
  exact ⟨v, hy, by rw [ha, hb]; exact same, by rw [ha, hb]; exact spaces_eq same⟩

/-- A numeric operand is literal in every namespace, even out of range.
The resolver leaves bounds checking to validation. -/
theorem numeric_slot (env : Resolve.Env) (k : ExternKind) (what : String) (i : Nat) :
    (space env k).resolve what (.num i) = .ok i := rfl

/-- The exact export sequence and final per-kind counters agree at any cursor. -/
theorem scan_group (env : Resolve.Env) (host : String) (rs : List Item) (a : Cursor)
    (bound : Bound env a.2 rs) :
    (compact host rs).foldlM (advance env) a = (ordinary host rs).foldlM (advance env) a :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.scan_group env host rs a bound

/-- The prefix witnesses its export list in item and alias order. -/
theorem scheduled (host : String) (rs : List Item) (env : Resolve.Env)
    (bound : Bound env [] rs) :
    Scheduled env (ordinary host rs) (expected rs) ∧
      Scheduled env (compact host rs) (expected rs) :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.scheduled host rs env bound

/-- The reference alone supplies resolution success. The compact candidate
has exactly the same payload and the stated export order. Hence any successful
Core projection of the reference also holds for the candidate. Metadata and
encoding groups are outside the result. -/
theorem resolve_private {host : String} {rs : List Item} {fs : List Text.ModuleField}
    {name : Option String} {a b : Resolve.Options} {u : Text.Module} {env : Resolve.Env}
    {o : Output} (hd : a.declareRefs = b.declareRefs) (hp : layout fs = fs)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ fs⟩ = .ok u)
    (he : Resolve.spaces (Resolve.prepared a u).fields = .ok env)
    (hr : Resolve.module_ a ⟨name, ordinary host rs ++ fs⟩ = .ok o)
    (hb : Bound env [] rs) :
    ∃ o', Resolve.module_ b ⟨name, compact host rs ++ fs⟩ = .ok o' ∧
      o'.payload = o.payload ∧ o'.payload.exports = expected rs :=
  Proofs.Wasm.Wax.Full.ImportSchedule.Preparation.resolve_private hd hp hx he hr hb

/-- Use the actual compact field walk, attaching an arbitrary private
declaration suffix. Only the ordinary text has a resolution premise. -/
theorem core_of_lowered_block (C : Lower.FieldCtx) (e : Elab.ModuleEnv) (loc : Loc)
    (md : Located (List UInt8)) (ds : List (Located ImportDecl)) (host : String)
    (rs : List Item) (hh : Lower.wasmName "an import module name" md.desc = .ok host)
    (dec : List.Forall₂ (Decoded C.info.remap) ds rs)
    (on : C.opts.compactImports = true) (len : ds.length ≥ 2)
    (fs : List Text.ModuleField) (name : Option String) (u : Text.Module) (env : Resolve.Env)
    (o : Target.Output) (m : Wasm.Module) (l : Bridge.Layout)
    (hx : SugarExpand.expandChecked ⟨name, ordinary host rs ++ layout fs⟩ = .ok u)
    (he : Resolve.spaces (Resolve.prepared {} u).fields = .ok env)
    (hr : Resolve.module_ {} ⟨name, ordinary host rs ++ layout fs⟩ = .ok o)
    (hc : Bridge.toCoreModule o.payload = .ok (m, l)) (hb : Bound env [] rs) :
    ∃ st o', Lower.lowerFields C [⟨.importGroup md ds, loc⟩] { env := e } = .ok st ∧
      Resolve.module_ { compactImports := true } ⟨name, st.out ++ layout fs⟩ = .ok o' ∧
      Bridge.toCoreModule o'.payload = .ok (m, l) ∧ o'.payload.exports = expected rs := by
  obtain ⟨st, hs, _, hp⟩ := lower_block C { env := e } loc md ds host rs hh dec
  obtain ⟨o', ho, same, ex⟩ := resolve_private (a := {}) (b := { compactImports := true })
    rfl (layout_idempotent fs) hx he hr hb
  exact ⟨st, o', hs, by simpa [hp, on, len] using ho, same ▸ hc, ex⟩

end Silmaril.Wasm.Wax.Full.ImportSchedule.Preparation
