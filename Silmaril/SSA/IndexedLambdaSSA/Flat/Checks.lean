module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Thms

/-! # Public clients of the scoped syntax and ordered entry institution -/

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Checks

open Silmaril.Isotope CategoryTheory
open LambdaSSA.Semantics.Interaction.Typed LambdaSSA.Semantics.Interaction.Typed.Ordered

private def mixed {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)

/-- A binder, even for unary elimination. -/
example (a : Operand .unaryBinary Nat 1) (r : Flat .unaryBinary Nat 1 2) :
    (Flat.switch .unary a (fun _ => r)).expand 0 = .let₁ a.expand (r.expand 0) := rfl

example (a : Operand .mixed Nat 1) (r : Fin 2 → Flat .mixed Nat 1 2) :
    Flat.switch mixed a r ≠ Flat.switch (.binary (by decide)) a r := by
  intro h; cases h

example (a : Operand .mixed Nat 1) (r : Fin 2 → Flat .mixed Nat 1 2) :
    (Flat.switch mixed a r).expand 0 = (Flat.switch (.binary (by decide)) a r).expand 0 := rfl

/-- The last two arms read the capture across the hidden residual-sum binder. -/
example : (Flat.switch mixed (.bv 0) (fun _ : Fin 3 => .br 0 (.bv 1)) : Flat .mixed Nat 1 1).expand 0 =
    .case (.bv 0) (.br 0 (.bv 1)) (.case (.bv 0) (.br 0 (.bv 2)) (.br 0 (.bv 2))) := rfl

/-- Across the block and arm binders, substitution replaces only the capture. -/
private def captured : FiniteCFG .mixed Nat 1 1 1 :=
  ⟨.br 0 (.bv 0), fun _ => .switch mixed (.bv 0) (fun _ : Fin 3 => .br 1 (.bv 2))⟩

example : ((captured.subst (fun _ => .op 7 (.bv (0 : Fin 1)))).expand 0).block 0 =
    .case (.bv 0) (.br 1 (.op 7 (.bv 2)))
      (.case (.bv 0) (.br 1 (.op 7 (.bv 3))) (.br 1 (.op 7 (.bv 3)))) := rfl

private def trace (op : Nat) (_ : Value Unit) (s : List Nat) (v : Value Unit) (t : List Nat) :=
  v = .unit ∧ t = op :: s

/-- Project the first field. The second primitive still runs, after the first. -/
example : Operand.Eval trace (fun _ => .unit)
    (.get mixed (0 : Fin 2) (.tuple (.binary (by decide))
      (fun i : Fin 2 => .op i.val (.bv (0 : Fin 1)))) : Operand .mixed Nat 1) [] .unit [1, 0] :=
  .let₂ (.pair (.op .var ⟨rfl, rfl⟩) (.op .var ⟨rfl, rfl⟩)) .var

/-- Block zero receives a three-way sum over the shared entry context. -/
private def route (Φ : Type) : FiniteCFG .mixed Φ 1 3 1 where
  entry := .br 0 (.inj mixed (1 : Fin 3) (.bv 0))
  block _ := .switch mixed (.bv 0) (fun i : Fin 3 => .br (i.natAdd 1) (.bv 0))

example {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ] (A : Fin 3 → τ) :
    (route Φ).Typed (.snoc .nil (A 1)) (fun _ => sumTy A) A := by
  refine ⟨.br (.inj A (.var rfl)), fun _ => .switch A (.var rfl) (fun i => .br ?_)⟩
  rw [Isotope.SSA.FiniteSum.append_right]
  exact .var rfl

example (x : Value Unit) (s : List Nat) :
    FiniteCFG.Eval trace (fun _ => x) (route Nat) s 1 x s :=
  ⟨0, variant (1 : Fin 3) x, s, .br (.inr (.inl .var)),
    .step 0 (.switch 1 .var (.br .var)) (.exit 1 x s)⟩

variable {κ : Type 1} (P : FlatInstitution.Signature.{0,0} κ)

/-- A typable label-free table. An entry capture supplies the empty scrutinee. -/
private def impossible : Entry.Table .indexed P (.snoc .nil .empty) (Fin.elim0 : Fin 0 → Ty κ) where
  blocks := 0
  internal := Fin.elim0
  code := ⟨.switch (.indexed (.inl rfl)) (.bv 0) Fin.elim0, Fin.elim0⟩
  typed := ⟨.switch Fin.elim0 (.var rfl) (fun i => i.elim0), fun i => i.elim0⟩

example : (impossible P).expand.blocks = 1 := rfl
example : (impossible P).expand.code.entry = .br (0 : Fin 1) (.abort (.bv 0)) := rfl
example : Entry.Table.quote .indexed (impossible P).expand ≠ impossible P :=
  fun h => Nat.one_ne_zero (congrArg Entry.Table.blocks h)

/-- A noninjective opcode map with a genuine change in Boolean effects. -/
private def ops (Φ : Type) (eff : Bool) : FlatInstitution.Signature.{0,0} κ :=
  @FlatInstitution.Signature.mk κ Φ ⟨fun _ => .unit, fun _ => .unit⟩ ⟨fun _ => eff⟩

private def collapse : ops (κ := κ) Bool true ⟶ ops Unit false :=
  ⟨⟨fun _ => (), id, fun _ => false, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩

example [AtomValues κ] (Events : Type → Type) {n : Nat} {β : BoundCtx (Ty κ) n}
    (s : Entry.Sentence .mixed (ops Bool true) β) :
    ((Entry.roomFunctor Events .mixed β).map collapse).sen s.cls = (s.map collapse).cls :=
  Entry.map_cls Events collapse s

end Silmaril.SSA.IndexedLambdaSSA.Flat.Checks
