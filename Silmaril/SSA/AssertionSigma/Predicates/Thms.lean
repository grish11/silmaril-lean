module

public import Silmaril.SSA.AssertionSigma.Predicates.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Predicates

/-! # Observable assertion connectives with effective codes or finitely many names -/

public section

namespace Silmaril.SSA.AssertionSigma

open _root_.SSA.SepAlg
open Nat.Partrec (Code)
open AssertionPowerset (Heap wand)

variable {X Y : Type*} [Primcodable X] [Primcodable Y] {P Q : Set X}

theorem enumerable_inter (h : P ∈ enumerable X) (k : Q ∈ enumerable X) :
    P ∩ Q ∈ enumerable X :=
  Proofs.enumerable_inter h k

theorem enumerable_union (h : P ∈ enumerable X) (k : Q ∈ enumerable X) :
    P ∪ Q ∈ enumerable X :=
  Proofs.enumerable_union h k

/-- A partial recursive choice of a witness, defined exactly on the projection. -/
theorem enumerable_select {R : Set (X × Y)} (h : R ∈ enumerable (X × Y)) :
    ∃ f : X →. Y, Partrec f ∧ (∀ x y, y ∈ f x → (x, y) ∈ R) ∧
      (∀ x, (f x).Dom ↔ ∃ y, (x, y) ∈ R) :=
  Proofs.enumerable_select h

/-- Existential quantification over any effectively coded type. Joint
semidecidability gives the uniformity missing from arbitrary countable unions. -/
theorem enumerable_exists {R : Set (X × Y)} (h : R ∈ enumerable (X × Y)) :
    {x | ∃ y, (x, y) ∈ R} ∈ enumerable X :=
  Proofs.enumerable_exists h

/-- Effective splitting suffices even when the set of decompositions is infinite. -/
theorem enumerable_star [SSA.SepAlg X] (j : REPred (fun z : X × X × X => Join z.2.1 z.2.2 z.1))
    (h : P ∈ enumerable X) (k : Q ∈ enumerable X) : star P Q ∈ enumerable X :=
  Proofs.enumerable_star j h k

theorem not_enumerable_forall :
    ∃ P : Set (Code × ℕ), PrimrecPred (· ∈ P) ∧ {c | ∀ n, (c, n) ∈ P} ∉ enumerable Code :=
  Proofs.not_enumerable_forall

/-- A test can be used with either polarity exactly when it is decidable by an algorithm. -/
theorem enumerable_both : P ∈ enumerable X ∧ Pᶜ ∈ enumerable X ↔ ComputablePred (· ∈ P) := by
  classical
  exact ComputablePred.computable_iff_re_compl_re.symm

namespace TwoCells

variable {V : Type} [Primcodable V]

theorem get_primrec (b : Bool) : Primrec (fun h : Heap Bool V => h.get b) :=
  Proofs.get_primrec b

theorem join_primrec : PrimrecPred (fun z : Heap Bool V × Heap Bool V × Heap Bool V =>
    Join z.2.1 z.2.2 z.1) :=
  Proofs.join_primrec

theorem initial_primrec : Primrec initial := Proofs.initial_primrec

theorem bounded_primrec : PrimrecPred (· ∈ bounded) := Proofs.bounded_primrec

/-- The missing cell can be filled with any time bound. -/
theorem wand_iff_nonhalting (c : Code) :
    initial c ∈ wand Set.univ bounded ↔ ¬ (c.eval 0).Dom :=
  Proofs.wand_iff_nonhalting c

/-- The magic wand can leave the semidecidable tests even with a primitive
recursive antecedent, consequent and separation relation. -/
theorem wand_not_enumerable : wand Set.univ bounded ∉ enumerable (Heap Bool Code) :=
  Proofs.wand_not_enumerable

end TwoCells

open _root_.SSA.Nom
open scoped Pointwise

variable {Atom H : Type*} {S : Set Atom} {R T : Set H}

theorem supported_compl [MulAction (FinPerm Atom) H] (h : R ∈ supported S) : Rᶜ ∈ supported S :=
  fun π k => by rw [Set.smul_set_compl, h π k]

theorem supported_sUnion [MulAction (FinPerm Atom) H] {U : Set (Set H)}
    (h : U ⊆ supported S) : ⋃₀ U ∈ supported S :=
  Proofs.supported_sUnion h

/-- A fixed set of names gives the countable closure needed for iteration. -/
instance [MulAction (FinPerm Atom) H] : ChainClosed (supported (Y := H) S) where
  empty_mem _ _ := by simp
  union_mem c := supported_sUnion (fun _ ⟨n, e⟩ => e ▸ (c n).property)

variable [SSA.NomSepAlg Atom H]

theorem supported_star (h : R ∈ supported S) (k : T ∈ supported S) : star R T ∈ supported S :=
  Proofs.supported_star h k

theorem supported_wand (h : R ∈ supported S) (k : T ∈ supported S) : wand R T ∈ supported S :=
  Proofs.supported_wand h k

theorem nominal_separation (p : R ∈ nominal Atom H) (q : T ∈ nominal Atom H) :
    star R T ∈ nominal Atom H ∧ wand R T ∈ nominal Atom H :=
  Proofs.nominal_separation p q

end Silmaril.SSA.AssertionSigma
