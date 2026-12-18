module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideGive.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KTbl
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_frel_tbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) : v.2.1.toTbl = u.2.1.toTbl := by
  obtain ⟨D₁, σ₁, σ₂, g₁, q⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ => exact hP.tbl.symm.trans hsp.tbl

theorem proof_frel_known_sub {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : FRelOf sem E I d u v) (hK : Known E u.1 u.2.1 u.2.2) : v.1 ⊆ u.1 := by
  obtain ⟨D₁, σ₁, σ₂, g₁, q⟩ := v
  obtain ⟨ρ₁, -, hJ, -, hsub, -⟩ := h
  cases hJ with
  | mk _ _ hfit _ _ =>
    obtain ⟨z, hz⟩ := hfit
    exact (hsub z hz).trans (Finset.union_subset subset_rfl (hK.supp_whole hz))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable (M) (sem) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
  (G : Finset 𝔸) (F : E.Q → Prop) (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop)
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
  (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A')

theorem proof_s4TblOk : S4TblOk sem M E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr p hp
  obtain ⟨p₀, hp₀, -⟩ := hFr.head
  have hpm₀ : p₀ ∈ Ls := List.mem_of_mem_head? hp₀
  have hT : ∀ q ∈ Ls, q.2.r.2.1.toTbl = u.2.1.toTbl := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, hpool, -⟩ := (hFr.i1 q hq).real
    rw [hpool]
    exact proof_frel_tbl (hFr.rounds.rounds q.1 (List.mem_map_of_mem hq)).rel
  rw [hT p hp, ← hT p₀ hpm₀]
  exact ssg_tbl hFr hp₀

theorem proof_s4TokOk : S4TokOk sem M E own G F Jr J sd c τ := by
  intro _ ot _ _ _ _
  cases ot with
  | some Q => exact fun _ => Set.empty_subset _
  | none => exact fun _ => rfl

theorem proof_s4DGrowOk : S4DGrowOk sem M E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr p hp
  have hOk := hFr.i1 p hp
  obtain ⟨-, -, -, -, -, hr, -⟩ := hOk.real
  have hv : p.1.2.1 ⊆ u.1 :=
    proof_frel_known_sub (hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)).rel hFr.rounds.known
  have hrv : p.2.r.1 ⊆ u.1 := hr.trans hv
  exact ⟨hOk.startD.trans hrv, hrv⟩

end

end SSA.V7f394f5c.SC.Pool
