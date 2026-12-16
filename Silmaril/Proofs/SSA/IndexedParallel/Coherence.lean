module

public import Silmaril.SSA.IndexedParallel.Semantics

public import Silmaril.Semantics.Elgot.Parallel.Thms
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open IndexedProducts (Tuple)
open Elgot (ParallelPairing)

universe v
variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
variable {k l : Nat} (F : ParallelPairing m)

namespace Proofs

variable {A B C : Type v} [AddCommMonoid A]

/-- A symmetric lax monoidal functor maps a commutative monoid to a commutative monoid.
Using this construction locally avoids imposing an addition on computations. -/
private def plus (x y : m A) := (fun p => p.1 + p.2) <$> F.pair x y

private theorem plus_map (f : B → A) (g : C → A) (x : m B) (y : m C) :
    plus F (f <$> x) (g <$> y) = (fun p => f p.1 + g p.2) <$> F.pair x y := by
  rw [plus, ← F.natural, Functor.map_map]
  rfl

private theorem plus_assoc (x y z : m A) : plus F (plus F x y) z = plus F x (plus F y z) := by
  let add : A × A → A := fun p => p.1 + p.2
  have h := plus_map F add id (F.pair x y) z
  have h' := plus_map F id add x (F.pair y z)
  rw [id_map] at h h'
  change plus F (add <$> F.pair x y) z = plus F x (add <$> F.pair y z)
  rw [h, h', ← F.assoc x y z, Functor.map_map]
  exact congrArg (· <$> _) (funext fun p => add_assoc p.1.1 p.1.2 p.2)

private theorem plus_comm (x y : m A) : plus F x y = plus F y x := by
  unfold plus
  rw [← F.swap x y, Functor.map_map]
  exact congrArg (· <$> _) (funext fun p => add_comm p.1 p.2)

private theorem plus_zero (x : m A) : plus F x (pure 0) = x := by
  rw [plus, F.pair_pure_right, Functor.map_map]
  simp only [add_zero]
  exact id_map _

private abbrev monoid : AddCommMonoid (m A) where
  zero := pure 0
  add := plus F
  add_assoc := plus_assoc F
  add_comm := plus_comm F
  add_zero := plus_zero F
  zero_add x := (plus_comm F _ x).trans (plus_zero F x)
  nsmul := @nsmulRec (m A) ⟨pure 0⟩ ⟨plus F⟩

set_option backward.isDefEq.respectTransparency false in
private theorem sum_fork (Y : Fin k → Type v) (g : ∀ i, Y i → A) (a : ∀ i, m (Y i)) :
    letI := monoid (A := A) F
    (fun x : Tuple Y => ∑ i, g i (x i)) <$> fork F Y a = ∑ i, g i <$> a i := by
  let _ := monoid (A := A) F
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [fork, map_pure, Fin.sum_univ_zero]
    rfl
  | one =>
    simp only [fork, Functor.map_map, Fin.sum_univ_one]
    rfl
  | more k _ ih =>
    rw [Fin.sum_univ_succ (fun i => g i <$> a i)]
    change _ = plus F (g 0 <$> a 0) (∑ i, (Fin.tail g) i <$> (Fin.tail a) i)
    rw [← ih (Fin.tail Y) (Fin.tail g) (Fin.tail a), plus_map, fork, Functor.map_map]
    congr 1
    funext p
    exact Fin.sum_univ_succ _

/-- Use a Kleisli retraction on the image. The comparison computation itself
is a fallback, so this argument also works with an empty value type. -/
private theorem map_inj {f : B → C} (h : Function.Injective f) :
    Function.Injective (fun x : m B => f <$> x) := by
  classical
  intro x y eq
  let g (z : C) : m B := if hz : ∃ b, f b = z then pure hz.choose else x
  have inv (b : B) : g (f b) = pure b := by
    have hb : ∃ a, f a = f b := ⟨b, rfl⟩
    simp only [g, dite_eq_left hb, h hb.choose_spec]
  have hh := congrArg (fun c : m C => c >>= g) eq
  simpa only [bind_map_left, inv, bind_pure] using hh

variable {I J : Type} [Fintype J]

private def tag (Y : I → Type v) (i : I) (y : Y i) : Multiset (Sigma Y) := {⟨i, y⟩}

private def graph (Y : I → Type v) (p : J ≃ I) (x : ∀ j, Y (p j)) :=
  ∑ j, tag Y (p j) (x j)

private theorem graph_inj (Y : I → Type v) (p : J ≃ I) : Function.Injective (graph Y p) := by
  intro x y h
  funext i
  have hi : Sigma.mk (p i) (x i) ∈ graph Y p x := Multiset.mem_sum.mpr
    ⟨i, Finset.mem_univ _, Multiset.mem_singleton.mpr rfl⟩
  rw [h] at hi
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hi
  obtain ⟨e, eq⟩ := Sigma.mk.inj (Multiset.mem_singleton.mp hj)
  cases p.injective e
  exact eq_of_heq eq

theorem fork_reindex (Y : Fin k → Type v) (p : Fin l ≃ Fin k) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i => x (p i)) <$> fork F Y a =
      fork F (Y ∘ p) (fun i => a (p i)) := by
  apply map_inj (graph_inj Y p)
  simp only [Functor.map_map, graph]
  have h (x : Tuple Y) : ∑ i, tag Y (p i) (x (p i)) = ∑ j, tag Y j (x j) :=
    p.sum_comp (fun j => tag Y j (x j))
  simp only [h]
  let _ := monoid (A := Multiset (Sigma Y)) F
  exact (sum_fork F Y (tag Y) a).trans
    ((p.sum_comp (fun i => tag Y i <$> a i)).symm.trans
      (sum_fork F (Y ∘ p) (fun i => tag Y (p i)) (fun i => a (p i))).symm)

theorem fork_group (Y : Fin k → Type v) (d : Fin l → Nat) (p : (Σ i, Fin (d i)) ≃ Fin k)
    (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i j => x (p ⟨i, j⟩)) <$> fork F Y a =
      fork F (fun i => (j : Fin (d i)) → Y (p ⟨i, j⟩))
        (fun i => fork F (fun j => Y (p ⟨i, j⟩)) (fun j => a (p ⟨i, j⟩))) := by
  let D (i : Fin l) (j : Fin (d i)) := Y (p ⟨i, j⟩)
  let g (i : Fin l) (x : Tuple (D i)) := ∑ j, tag Y (p ⟨i, j⟩) (x j)
  let G (x : ∀ i, Tuple (D i)) := ∑ i, g i (x i)
  have hG : Function.Injective G := by
    have eq : G = graph Y p ∘ (Equiv.piCurry D).symm := by
      funext x
      exact (Fintype.sum_sigma (fun t => tag Y (p t) (x t.1 t.2))).symm
    rw [eq]
    exact (graph_inj Y p).comp (Equiv.piCurry D).symm.injective
  apply map_inj hG
  simp only [Functor.map_map]
  have h (x : Tuple Y) : G (fun i j => x (p ⟨i, j⟩)) = ∑ i, tag Y i (x i) :=
    (Fintype.sum_sigma (fun t => tag Y (p t) (x (p t)))).symm.trans
      (p.sum_comp (fun i => tag Y i (x i)))
  simp only [h]
  let _ := monoid (A := Multiset (Sigma Y)) F
  rw [sum_fork]
  let b (i : Fin l) := fork F (D i) (fun j => a (p ⟨i, j⟩))
  change _ = (fun x => ∑ i, g i (x i)) <$> fork F (fun i => Tuple (D i)) b
  rw [sum_fork, ← p.sum_comp (fun i => tag Y i <$> a i), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (sum_fork F (D i) (fun j => tag Y (p ⟨i, j⟩)) (fun j => a (p ⟨i, j⟩))).symm

theorem fork_natural (Y Z : Fin k → Type v) (f : ∀ i, Y i → Z i) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => fun i => f i (x i)) <$> fork F Y a =
      fork F Z (fun i => f i <$> a i) := by
  have inj : Function.Injective (fun x : Tuple Z => ∑ i, tag Z i (x i)) :=
    graph_inj Z (Equiv.refl _)
  apply map_inj inj
  simp only [Functor.map_map]
  let _ := monoid (A := Multiset (Sigma Z)) F
  rw [sum_fork F Y (fun i y => tag Z i (f i y)), sum_fork]
  simp only [Functor.map_map]

end Proofs
end Silmaril.SSA.IndexedParallel
