module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Entry.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Flat.Semantics.Thms

/-! # Relating the written path to the native table used in an entry comparison -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open LambdaSSA.Semantics.Interaction.Typed.Ordered

universe u v w x

theorem table_eval {κ : Type (u + 1)} {P : FlatInstitution.Signature.{u,v} κ} {n e : Nat}
    {β : BoundCtx (Ty κ) n} {D : Fin e → Ty κ} {p : Profile} (a : Flat.Entry.Table p P β D)
    {α : Type w} {σ : Type x} {instr : P.Instr → Value α → σ → Value α → σ → Prop}
    {env : LambdaSSA.Semantics.Env α} {s t : σ} {out : Nat} {z : Value α} :
    LambdaSSA.Semantics.Region.Eval instr env a.expand.code.erase s out z t ↔
      ∃ i, out = i.val ∧ FiniteCFG.Eval instr env a.code s i z t := by
  obtain ⟨b, R, g, h⟩ := a
  cases e with
  | zero =>
    cases b with
    | zero => exact iff_of_false g.pad_no_exit (fun h => h.elim (fun i _ => i.elim0))
    | succ b => exact g.eval_iff 0
  | succ e => exact g.eval_iff 0

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat
