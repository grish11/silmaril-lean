module

import Silmaril.SSA.IndexedLambdaSSA.Tiers.Thms

/-! # Arity, scoping and relabelling regressions for the two lower tiers -/

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Checks

open Silmaril.Isotope CategoryTheory
open Isotope.Institution (InstrSig)
open Theory

private def ix {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)

private def nilTuple : Seq.Term .mixed Empty Bool 0 :=
  ⟨.tuple ix Fin.elim0, fun i => i.elim0⟩

example : nilTuple.lower = .unit := rfl

private def one : Seq.Term .unaryBinary Empty Bool 1 :=
  ⟨.tuple .unary (fun _ => .bv 0), fun _ => trivial⟩

example : one.lower = .bv 0 := rfl

/-- No unary injection can sneak into LetSeq by expanding to its argument. -/
example : ¬ Fits false (Iter.inj .unary 0 one.val) := fun h => Bool.noConfusion h.1

example : ¬ Fits true (Iter.iter one.val (.bv 0)) := id

private def sig : InstrSig (Ty Unit) Bool :=
  @InstrSig.mk _ _ Bool ⟨fun _ => .unit, fun _ => .unit⟩ ⟨fun _ => false⟩

private def merge : sig ⟶ sig :=
  ⟨fun _ => false, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private def index : TypingIndex (Ty Unit) := ⟨0, .nil, .product .unit .unit⟩

private def calls (f : Spelling .mixed 2) : Seq.Side .mixed (Ctx.nil (ν := Empty)) sig index :=
  Seq.select ⟨.tuple f (fun _ => .op true nilTuple.val), fun _ => nilTuple.property⟩
    (.pair (.op .unit) (.op .unit))

example : (calls ix).term ≠ (calls (.binary (by decide))).term := by
  intro h
  cases congrArg Subtype.val h

example : (Seq.split .mixed _ sig index).classOf (calls ix) =
    (Seq.split .mixed _ sig index).classOf (calls (.binary (by decide))) :=
  (Selected.class_eq_iff _ _).mpr rfl

example : (Seq.map merge (calls ix)).native.1 = .pair (.op false .unit) (.op false .unit) :=
  (Seq.map merge (calls ix)).agrees.symm

private def fourth : Seq.Term .mixed Empty Bool 1 :=
  ⟨.get ix (3 : Fin 4) (.tuple ix (fun _ : Fin 4 => .bv 0)), fun _ => trivial⟩

example : fourth.lower =
    .let₂ (.let₂ (.let₂ (.pair (.bv 0) (.pair (.bv 0) (.pair (.bv 0) (.bv 0))))
      (.bv 0)) (.bv 0)) (.bv 0) := rfl

private def none : Case.Term .mixed Empty Bool 1 :=
  ⟨.matchSum ix (.bv 0) Fin.elim0, rfl, trivial, fun i => i.elim0⟩

example : none.lower = .abort (.bv 0) := rfl

private def singleton : Case.Term .mixed Empty Bool 1 :=
  ⟨.matchSum ix (.op true (.bv 0)) (fun _ : Fin 1 => .bv 1), rfl, trivial, fun _ => trivial⟩

example : singleton.lower = .let₁ (.op true (.bv 0)) (.bv 1) := rfl

/-- The last arm uses an outer variable, beyond both the payload and the temporary. -/
private def last : Case.Term .mixed Empty Bool 1 :=
  ⟨.matchSum ix (.inj ix (2 : Fin 3) (.bv 0)) (fun _ : Fin 3 => .bv 1),
    rfl, ⟨rfl, trivial⟩, fun _ => trivial⟩

example : last.lower =
    .case (.inr (.inr (.bv 0))) (.bv 1) (.case (.bv 0) (.bv 2) (.bv 2)) := rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Checks
