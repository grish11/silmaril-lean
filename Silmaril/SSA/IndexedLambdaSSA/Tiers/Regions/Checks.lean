module

import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Thms

/-! # Selected jumps and switches, including a switch with no external exits -/

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Checks

open CategoryTheory CategoryTheory.Limits Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic

private def sig : InstrSig (Ty Unit) Bool :=
  @InstrSig.mk _ _ Bool ⟨fun _ => .unit, fun _ => .unit⟩ ⟨fun _ => true⟩

private def merge : sig ⟶ sig :=
  ⟨fun _ => false, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private def ix {k : Nat} : Spelling .mixed k := .indexed (.inr rfl)

private def pairExit : Native.NativeIndex (Ty Unit) := ⟨0, .nil, 1, fun _ => .product .unit .unit⟩

private def calls (s : Spelling .mixed 2) : Side .mixed sig pairExit :=
  select ⟨.br 0 (.tuple s (fun _ => .op true (.tuple ix Fin.elim0))),
    .br rfl (.tuple (fun _ => Ty.unit) (fun _ => .op (.tuple Fin.elim0 (fun i => i.elim0))))⟩
    (.br (0 : Fin 1) ⟨trivial, trivial⟩ (.pair (.op .unit) (.op .unit)))

example : (calls ix).term ≠ (calls (.binary (by decide))).term := by
  intro h
  cases congrArg Subtype.val h

example : (split .mixed sig pairExit).classOf (calls ix) =
    (split .mixed sig pairExit).classOf (calls (.binary (by decide))) :=
  (Selected.class_eq_iff _ _).mpr rfl

example : (map merge (calls ix)).native.1 = .br 0 (.pair (.op false .unit) (.op false .unit)) :=
  Binary.map_code merge (calls ix).native

private def noExit : Native.NativeIndex (Ty Unit) := ⟨1, .snoc .nil .empty, 0, Fin.elim0⟩

/-- An empty switch lowers to an abort at a private label. -/
private def impossible : Side .mixed sig noExit :=
  select ⟨.matchSum ix (.var 0) Fin.elim0, .matchSum Fin.elim0 (.var rfl) (fun i => i.elim0)⟩
    (.cfg (fun _ => Ty.unit) (.br 0 (by decide) (.abort .bv)) (fun _ => .br 0 trivial .unit))

example : impossible.native.1 = .cfg (.br 0 (.abort (.var 0))) 1 (fun _ => .br 0 .unit) := rfl

private def one : Native.NativeIndex (Ty Unit) := ⟨1, .snoc .nil .unit, 1, fun _ => .unit⟩

private def singleton : Side .unaryBinary sig one :=
  select ⟨.matchSum .unary (.op true (.var 0)) (fun _ => .br 0 (.var 0)),
    .matchSum (fun _ => Ty.unit) (.op (.var rfl)) (fun _ => .br rfl (.var rfl))⟩
    (.let₁ (by decide) (.op .bv) (.br (0 : Fin 1) (by decide) .bv))

example : singleton.native.1 = .let₁ (.op true (.var 0)) (.br 0 (.var 0)) := rfl

/-- Keep an outer variable live across the hidden sum temporary. -/
private def third : Side .mixed sig one :=
  select ⟨.matchSum ix (.inj ix (2 : Fin 3) (.var 0)) (fun _ : Fin 3 => .br 0 (.var 1)),
    .matchSum (fun _ => Ty.unit) (.inj (fun _ => Ty.unit) (.var rfl)) (fun _ => .br rfl (.var rfl))⟩
    (.case (A := .unit) (B := .coprod .unit .unit) (by decide) (.inr (.inr .bv))
      (.br (0 : Fin 1) (by decide) .bv)
      (.case (by decide) .bv (.br (0 : Fin 1) (by decide) .bv) (.br (0 : Fin 1) (by decide) .bv)))

example : third.native.1 =
    .case (.inr (.inr (.var 0))) (.br 0 (.var 1)) (.case (.var 0) (.br 0 (.var 2)) (.br 0 (.var 2))) := rfl

open DeadBlock

example : ¬ ((Structural.indexed .mixed).obj sig).Sat (Structural.initial sig)
    (equate (quoted sig .mixed .unit) (quoted sig .mixed .empty)) := by
  intro h
  cases (sat_initial_iff sig .mixed _ _).mp h

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]

example (M : ((coherent J .mixed).obj sig).Mod) :
    ((coherent J .mixed).obj sig).Sat M (equate (quoted sig .mixed .unit) (quoted sig .mixed .empty)) :=
  sat_coherent_of_code J .mixed M _ _ rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Checks
