module

public import Silmaril.SSA.IndexedParallel.Semantics
public import Silmaril.Semantics.Elgot.Parallel.Thms
import Silmaril.Proofs.SSA.IndexedParallel.Pairing

/-! # Recovering binary pairing and its strict arrows from finite parallel composition -/

@[expose] public section

namespace Silmaril.SSA.IndexedParallel

open IndexedProducts (Tuple)
open Elgot (ParallelPairing)

universe v
variable {m : Type v → Type v} [Monad m] [LawfulMonad m]
variable {k l : Nat} (F : ParallelPairing m)

theorem fork_two (Y : Fin 2 → Type v) (a : ∀ i, m (Y i)) :
    (fun x : Tuple Y => (x 0, x 1)) <$> fork F Y a = F.pair (a 0) (a 1) :=
  Proofs.fork_two F Y a

theorem fork_faithful (G : ParallelPairing m)
    (h : ∀ (k : Nat) (Y : Fin k → Type v) (a : ∀ i, m (Y i)), fork F Y a = fork G Y a) :
    F = G :=
  Proofs.fork_faithful F G h

variable {m' : Type v → Type v} [Monad m'] [LawfulMonad m']

theorem preserves_fork_iff (G : ParallelPairing m') (ψ : ∀ {A : Type v}, m A → m' A)
    (hp : ∀ {A : Type v} (a : A), ψ (pure a) = pure a)
    (hm : ∀ {A B : Type v} (f : A → B) (a : m A), ψ (f <$> a) = f <$> ψ a) :
    (∀ (k : Nat) (Y : Fin k → Type v) (a : ∀ i, m (Y i)),
      ψ (fork F Y a) = fork G Y (fun i => ψ (a i))) ↔
    (∀ {A B : Type v} (x : m A) (y : m B), ψ (F.pair x y) = G.pair (ψ x) (ψ y)) :=
  Proofs.preserves_fork_iff F G ψ hp hm

open Silmaril.Isotope LetIter.ProofRelevant.Semantics LetParIter.Institution
open Silmaril.Isotope.Institution (InstrSig)

universe u
variable {τ ε : Type u} [TypeFormers τ] [Subtyping τ] [TypeModel.{u, v} τ] [Bot ε]
variable {P : InstrSig τ ε} {M N : Model P}

theorem model_map_fork (f : Model.Hom M N) (Y : Fin k → Type v) (a : ∀ i, M.Carrier (Y i)) :
    f.app (fork M.pairing Y a) = fork N.pairing Y (fun i => f.app (a i)) :=
  Proofs.model_map_fork f Y a

end Silmaril.SSA.IndexedParallel
