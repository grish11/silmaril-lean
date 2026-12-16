module

public import Silmaril.SSA.CalculusInstitution.KleisliImageModels
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-! # An indexed effect with no generic computation -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory
open _root_.SSA (Sig IndexedElgotFreyd Distributive Interp)

universe u v w

/-- A sequence which eventually stops changing. For a sequence of
computations the bound is uniform over the entire input context. -/
def Stationary (X : Type w) := {f : ℕ → X // ∃ n c, ∀ i, n ≤ i → f i = c}

namespace Stationary

variable {X Y Z : Type w}

def constant (x : X) : Stationary X := ⟨fun _ => x, 0, x, fun _ _ => rfl⟩

def map (f : X → Y) (a : Stationary X) : Stationary Y :=
  ⟨fun i => f (a.val i), by
    obtain ⟨n, c, h⟩ := a.property
    exact ⟨n, f c, fun i hi => congrArg f (h i hi)⟩⟩

def zip (f : X → Y → Z) (a : Stationary X) (b : Stationary Y) : Stationary Z :=
  ⟨fun i => f (a.val i) (b.val i), by
    obtain ⟨m, x, hx⟩ := a.property
    obtain ⟨n, y, hy⟩ := b.property
    exact ⟨max m n, f x y, fun i h => congrArg₂ f (hx i ((le_max_left ..).trans h)) (hy i ((le_max_right ..).trans h))⟩⟩

def spike (n : ℕ) (x y : X) : Stationary X :=
  ⟨fun i => if i = n then x else y, n + 1, y, fun _ h => ite_eq_right (Nat.ne_of_gt h)⟩

theorem ext {a b : Stationary X} (e : ∀ i, a.val i = b.val i) : a = b :=
  Subtype.ext (funext e)

theorem at_eq {a b : Stationary X} (h : a = b) (i : ℕ) : a.val i = b.val i :=
  congrArg (fun t : Stationary X => t.val i) h

end Stationary

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : IndexedElgotFreyd.{w} V)

/-- All operations, including feedback, act coordinatewise. Unary operations
preserve the bound, binary operations take the maximum of the two bounds. -/
def sequences : IndexedElgotFreyd.{w} V where
  Hom Δ A := Stationary (E.Hom Δ A)
  reidx u := Stationary.map (E.reidx u)
  pure f := Stationary.constant (E.pure f)
  bind := Stationary.zip E.bind
  case := Stationary.zip E.case
  abort := Stationary.constant E.abort
  iter := Stationary.map E.iter
  reidx_id _ := Stationary.ext fun _ => E.reidx_id _
  reidx_comp _ _ _ := Stationary.ext fun _ => E.reidx_comp _ _ _
  reidx_pure _ _ := Stationary.ext fun _ => E.reidx_pure _ _
  pure_bind _ _ := Stationary.ext fun _ => E.pure_bind _ _
  bind_pure _ := Stationary.ext fun _ => E.bind_pure _
  bind_assoc _ _ _ := Stationary.ext fun _ => E.bind_assoc _ _ _
  reidx_bind _ _ _ := Stationary.ext fun _ => E.reidx_bind _ _ _
  inl_case _ _ := Stationary.ext fun _ => E.inl_case _ _
  inr_case _ _ := Stationary.ext fun _ => E.inr_case _ _
  case_ext l r := Stationary.ext fun i => E.case_ext (Stationary.at_eq l i) (Stationary.at_eq r i)
  abort_ext _ _ := Stationary.ext fun _ => E.abort_ext _ _
  reidx_iter _ _ := Stationary.ext fun _ => E.reidx_iter _ _
  iter_fix _ := Stationary.ext fun _ => E.iter_fix _
  iter_bind _ _ := Stationary.ext fun _ => E.iter_bind _ _
  iter_codiag _ := Stationary.ext fun _ => E.iter_codiag _
  iter_unif u _ _ h := Stationary.ext fun i => E.iter_unif u _ _ (Stationary.at_eq h i)

/-- Keep the primitives of an arbitrary interpretation constant. -/
def constantInterp {S : Sig} (I : Interp S E) : Interp S (sequences E) where
  base := I.base
  pop := I.pop
  eop f := Stationary.constant (I.eop f)

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
