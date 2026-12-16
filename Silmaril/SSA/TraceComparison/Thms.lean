module

public import Silmaril.SSA.TraceComparison.Defs
import Silmaril.Proofs.SSA.TraceComparison.Before

/-! Finite-feedback uniformity for **Neel Krishnaswami**'s *ssa-v2* pools.
New Silmaril proofs using the two-sided comparison of finite rounds.
See NOTICES/KrishnaswamiSSA and the finite comparison header for provenance. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Every pool step before exhaustion is a pool step with any feedback
continuation. Moves retain their marks, and genuine bottoms survive. -/
theorem sim (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    Sys.Sim (before M sem E) (sys M sem E) (Continues d) :=
  Proofs.sim d

/-- The same environment position witnesses divergence for every
continuation, including the original loop. -/
theorem divAt (r : PRel (Bnd d) InlRel σ ρ)
    (hv : DivBefore M sem E D σ q q') : DivAt M sem E D ρ q q' :=
  Proofs.divAt r hv

variable {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {n : ℕ} {a : A}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Unrolling the sole initial thread leaves the table and run token alone. -/
theorem one (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    PRel (Bnd d) InlRel (Cfg.one T t (Tree.rounds c n a) p o)
      (Cfg.one T t (Tree.cutOff c d n a) p o) :=
  ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] {Z : Type u}
  [Nominal 𝔸 A] [Nominal 𝔸 Z] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  {sd s : Finset 𝔸} {c' : Z → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {τ : A → Z}
  (H : UnifHyp M sem J J' sd c c' τ)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
  (hsd : sd ⊆ s) (ha : Supports (↑s : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
  (hm : (a, p) ∈ J s) (hs : s ⊆ D) (hk : Start E D T t p o q)
  (ho : StopOk sem (fun _ => ∅) o) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))

include H hle hsd ha hm hs hk ho hf

/-- Forward divergence at a fixed position with a finite round witness.
The state map can forget names and the pool-only tail can be infinite. -/
theorem unif_divAt (hv : DivBefore M sem E D (Cfg.one T t (Tree.rounds c n a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q q' :=
  (Le.unif_cutOff H hle n hsd ha hm).shows.divAt E D q t T o hs hk ho
    (fits_one_iff.mp hf) q' (divAt (one _) hv)

/-- The different observation of infinitely many marked moves also
transfers when witnessed within a finite number of feedback rounds. -/
theorem unif_infs (hv : (before M sem E).Inf (D, Cfg.one T t (Tree.rounds c n a) p o, q)) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ a)) p o) q :=
  (Le.unif_cutOff H hle n hsd ha hm).shows.infs E D q t T o hs hk ho
    (fits_one_iff.mp hf) ((sim _).inf ⟨rfl, rfl, one _⟩ hv)

end SSA.Pool.RoundPrefix
