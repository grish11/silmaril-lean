module

public import Silmaril.SSA.IndexedParallel.Semantics
public import Silmaril.Semantics.Elgot.Parallel.Thms

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open IndexedProducts (Tuple)
open Elgot (ParallelPairing)

universe v
variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
variable {k l : Nat} (F : ParallelPairing m)

namespace Proofs

set_option backward.isDefEq.respectTransparency false in
theorem fork_two (Y : Fin 2 → Type v) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => (x 0, x 1)) <$> fork F Y a = F.pair (a 0) (a 1) := by
  have h := F.natural id (Equiv.piUnique (Fin.tail Y)).symm (a 0) (a 1)
  rw [id_map] at h
  change _ <$> (Fin.consEquiv Y <$> F.pair (a 0) ((Equiv.piUnique (Fin.tail Y)).symm <$> a 1)) = _
  rw [← h, Functor.map_map, Functor.map_map]
  exact id_map _

variable {m' : Type v → Type v} [Monad m'] [LawfulMonad m']

set_option backward.isDefEq.respectTransparency false in
theorem preserves_fork_iff (G : ParallelPairing m') (ψ : ∀ {A : Type v}, m A → m' A)
    (hp : ∀ {A : Type v} (a : A), ψ (pure a) = pure a)
    (hm : ∀ {A B : Type v} (f : A → B) (a : m A), ψ (f <$> a) = f <$> ψ a) :
    (∀ (k : Nat) (Y : Fin k → Type v) (a : ∀ i, m (Y i)),
      ψ (fork F Y a) = fork G Y (fun i => ψ (a i))) ↔
    (∀ {A B : Type v} (x : m A) (y : m B), ψ (F.pair x y) = G.pair (ψ x) (ψ y)) := by
  constructor
  · intro h A B x y
    let Y : Fin 2 → Type v := Fin.cons A (fun _ => B)
    let a : ∀ i, m (Y i) := Fin.cons x (fun _ => y)
    change ψ (F.pair (a 0) (a 1)) = G.pair (ψ (a 0)) (ψ (a 1))
    rw [← fork_two F Y a, hm, h]
    exact fork_two G Y (fun i => ψ (a i))
  · intro h k Y a
    induction k using Nat.twoStepInduction with
    | zero => exact hp _
    | one => exact hm _ _
    | more k _ ih =>
      simp only [fork, hm, h, ih]
      rfl

theorem fork_faithful (G : ParallelPairing m)
    (h : ∀ (k : Nat) (Y : Fin k → Type v) (a : ∀ i, m (Y i)), fork F Y a = fork G Y a) :
    F = G := by
  have hh {A B : Type v} (x : m A) (y : m B) : F.pair x y = G.pair x y :=
    (preserves_fork_iff F G (fun x => x) (fun _ => rfl) (fun _ _ => rfl)).1 h x y
  have eq : @F.pair = @G.pair := funext fun _ => funext fun _ => funext fun x => funext fun y => hh x y
  cases F
  cases G
  cases eq
  rfl

open Silmaril.Isotope LetIter.ProofRelevant.Semantics LetParIter.Institution
open Silmaril.Isotope.Institution (InstrSig)

universe u
variable {τ ε : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]
variable {P : InstrSig τ ε} {M N : Model P}

theorem model_map_fork (f : Model.Hom M N) (Y : Fin k → Type v) (a : ∀ i, M.Carrier (Y i)) :
    f.app (fork M.pairing Y a) = fork N.pairing Y (fun i => f.app (a i)) := by
  have h {A B : Type v} (g : A → B) (x : M.Carrier A) : f.app (g <$> x) = g <$> f.app x := by
    rw [← bind_pure_comp, ← bind_pure_comp]
    exact (f.map_bind x _).trans (congrArg (N.bind (f.app x)) (funext fun v => f.map_pure (g v)))
  exact (preserves_fork_iff M.pairing N.pairing f.app f.map_pure h).2 f.map_pair k Y a

end Proofs
end Silmaril.SSA.IndexedParallel
