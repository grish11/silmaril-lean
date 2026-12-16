module

public import Silmaril.SSA.AssertionSigma.Predicates.Thms
import Silmaril.Proofs.SSA.AssertionSigma.EffectiveRepresentation

/-! # Transformer representation with semidecidable tests (*SSA v2*, §§4.2, 8) -/

public section

namespace Silmaril.SSA.AssertionSigma

variable {X Y : Type*} [Primcodable X] [Primcodable Y] {F : Set Y → Set X}

/-- Uniform positive observations of singletons recover the effective
graph. Only the values of F on semidecidable sets matter. -/
theorem effective_representation :
    PreservesCovers (enumerable Y) F ∧ REPred (fun z : X × Y => z.1 ∈ F {z.2}) ↔
      ∃! r, Represents (enumerable Y) F r ∧ REPred (fun z : X × Y => z.2 ∈ r z.1) :=
  Proofs.effective_representation

theorem partrec_graph {f : X →. Y} (hf : Partrec f) : REPred (fun z : X × Y => z.2 ∈ f z.1) :=
  Proofs.partrec_graph hf

/-- Binary meets characterize a partial recursive function on the given
codes. The joint condition on singleton images is part of the criterion. -/
theorem effective_partial_representation :
    PreservesCovers (enumerable Y) F ∧ REPred (fun z : X × Y => z.1 ∈ F {z.2}) ∧
      PreservesInter (enumerable Y) F ↔
      ∃! f : X →. Y, Partrec f ∧ Represents (enumerable Y) F (fun x => {y | y ∈ f x}) :=
  Proofs.effective_partial_representation

/-- On a countable carrier, singletons, finite unions and arbitrary
increasing sequence unions already give the entire powerset. -/
theorem all_of_chainClosed {Z : Type*} [Encodable Z] {A : Tests Z} [ChainClosed A]
    (single : ∀ z, {z} ∈ A) (union : ∀ P ∈ A, ∀ Q ∈ A, P ∪ Q ∈ A) : A = Set.univ :=
  Proofs.all_of_chainClosed single union

theorem enumerable_not_chainClosed : ¬ ChainClosed (enumerable Nat.Partrec.Code) :=
  Proofs.enumerable_not_chainClosed

end Silmaril.SSA.AssertionSigma
