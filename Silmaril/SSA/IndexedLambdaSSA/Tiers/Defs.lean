module

public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
public import Silmaril.SSA.Isotope.Institution.Relational.Inclusions.Thms

/-!
# The sequential fragments of indexed LetIter

The λSSA family follows Jad Ghalayini and Neel Krishnaswami.
These finite-arity presentations are new Silmaril extensions.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope
open IndexedProducts (fold)

universe u v
variable {p : Profile} {ν : Type u} {Φ : Type v} {n k : Nat}

/-- Check the constructors *before* expansion. Even a unary injection is
unavailable in LetSeq. No tier here admits an iteration node. -/
def Fits (sums : Bool) : {n : Nat} → Iter p ν Φ n → Prop
  | _, .fv _ | _, .bv _ => True
  | _, .op _ a | _, .get _ _ a => Fits sums a
  | _, .let₁ a b | _, .split _ a b => Fits sums a ∧ Fits sums b
  | _, .tuple _ a => ∀ i, Fits sums (a i)
  | _, .inj _ _ a => sums = true ∧ Fits sums a
  | _, .matchSum _ a b => sums = true ∧ Fits sums a ∧ ∀ i, Fits sums (b i)
  | _, .iter _ _ => False

namespace Seq

open LetSeq.LocallyNameless (Tm)

abbrev Term (p : Profile) (ν Φ : Type*) (n : Nat) := {a : Iter p ν Φ n // Fits false a}

def expand : {n : Nat} → (a : Iter p ν Φ n) → Fits false a → Tm ν Φ n
  | _, .fv x, _ => .fv x
  | _, .bv i, _ => .bv i
  | _, .op f a, h => .op f (expand a h)
  | _, .let₁ a b, h => .let₁ (expand a h.1) (expand b h.2)
  | _, .tuple _ a, h => fold .unit .pair (fun i => expand (a i) (h i))
  | _, .get _ i a, h => field (fun t => .let₂ t (.bv 1)) (fun t => .let₂ t (.bv 0)) i (expand a h)
  | _, .split _ a b, h => .let₂ (expand a h.1) (expand b h.2)
  | _, .inj _ _ _, h => nomatch h.1
  | _, .matchSum _ _ _, h => nomatch h.1
  | _, .iter _ _, h => False.elim h

abbrev embed (a : Tm ν Φ n) := Morphism.CaseIter.embed (Morphism.SeqCase.embed a)

end Seq

namespace Case

open LetCase.LocallyNameless (Tm)

abbrev Term (p : Profile) (ν Φ : Type*) (n : Nat) := {a : Iter p ν Φ n // Fits true a}

/-- A singleton still evaluates and binds the scrutinee. Further right
splits step over the temporary while keeping the arm's payload at zero. -/
def dispatch : {k n : Nat} → Tm ν Φ n → (Fin k → Tm ν Φ (n + 1)) → Tm ν Φ n
  | 0, _, a, _ => .abort a
  | 1, _, a, b => .let₁ a (b 0)
  | 2, _, a, b => .case a (b 0) (b 1)
  | _ + 3, _, a, b => .case a (b 0)
      (dispatch (.bv 0) (fun j => (b j.succ).underBinder))

def expand : {n : Nat} → (a : Iter p ν Φ n) → Fits true a → Tm ν Φ n
  | _, .fv x, _ => .fv x
  | _, .bv i, _ => .bv i
  | _, .op f a, h => .op f (expand a h)
  | _, .let₁ a b, h => .let₁ (expand a h.1) (expand b h.2)
  | _, .tuple _ a, h => fold .unit .pair (fun i => expand (a i) (h i))
  | _, .get _ i a, h => field (fun t => .let₂ t (.bv 1)) (fun t => .let₂ t (.bv 0)) i (expand a h)
  | _, .split _ a b, h => .let₂ (expand a h.1) (expand b h.2)
  | _, .inj _ i a, h => tag .inl .inr i (expand a h.2)
  | _, .matchSum _ a b, h => dispatch (expand a h.2.1) (fun i => expand (b i) (h.2.2 i))
  | _, .iter _ _, h => False.elim h

end Case
end Silmaril.SSA.IndexedLambdaSSA.Tiers
