module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRdOpq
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

variable {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
  {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}

theorem proof_frel_out_none {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) (a : 𝔸) : v.2.1.out.val a = none := by
  obtain ⟨ρ₁, hP, -⟩ := h
  cases ho : v.2.1.out.val a with
  | none => rfl
  | some e =>
    obtain ⟨y, -, hr⟩ := hP.out.left ho
    exact hr.1.elim

theorem proof_frel_rest_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}
    (h : FRelOf sem E₀ I d u v) : v.2.2.1.out.dom = u.2.1.out.dom := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, hP, hJ, -⟩ := h
  cases hJ with
  | mk hsp _ _ _ _ =>
    refine Finset.Subset.antisymm hsp.out_sub_right fun a ha => ?_
    rcases hsp.out.mem_dom.1 ha with h1 | h2
    · obtain ⟨e', he'⟩ := FMap.mem_dom_iff.1 h1
      obtain ⟨y, -, hr⟩ := hP.out.right he'
      exact hr.1.elim
    · exact h2

theorem proof_rd_rt_dom {a b c : Part 𝔸 W Fml} (h : Join a b c) : a.2.2.2.dom ⊆ c.2.2.2.dom := by
  rw [FMap.join_dom (part_join_iff.1 h).2.2.2]
  exact Finset.subset_union_left

theorem proof_frel_rdOpq
    (hK : Known E₀ u.1 u.2.1 u.2.2) (h : FRelOf sem E₀ I d u v) :
    v.2.2.1.toTbl = Tbl.nil ∧
    BigJoin (v.2.2.1.part (E₀.part v.2.2.2.2)) v.2.2.1.slots v.2.2.2.1 ∧
    Disjoint v.2.2.1.pool.dom v.2.2.1.out.dom ∧
    v.2.2.2.1.2.2.2.dom ⊆ v.1 ∧
    ∀ a ∈ v.2.1.out.dom, v.2.2.1.tok.val a = none := by
  have hno := proof_frel_out_none h
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨D₁, σ₁, σ₂, g₁, q₁⟩ := v
  obtain ⟨ρ₁, -, hJ, hDD, -⟩ := h
  cases hJ with
  | mk hsp hside hfit _ _ =>
    obtain ⟨z, hF⟩ := hfit
    refine ⟨hsp.nil, hside, Disjoint.mono hsp.pool_sub_right hsp.out_sub_right hF.out, ?_,
      fun a ha => ?_⟩
    · have hz : Supports (↑D : Set 𝔸) z := Cfg.supports_prod hK.pool
        (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hF.prod
      obtain ⟨r, -, hj⟩ := (hsp.fitsAt_left hside hF).prod.take Cfg.env_mem_slots
      have hj' : Join g₁ r z := hj
      have hzt : z.2.2.2.dom ⊆ D := FMap.dom_subset_of_supports fun π hπ =>
        congrArg (fun y : Part 𝔸 W Fml => y.2.2.2) (hz π hπ)
      exact (proof_rd_rt_dom hj').trans (hzt.trans hDD)
    · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 ha
      rw [hno a] at he
      cases he

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_s4RdOpqOk : S4RdOpqOk sem M E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr p hp
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)
  exact proof_frel_rdOpq hFr.rounds.known hR.rel

theorem proof_s4RestOutOk : S4RestOutOk sem M E own G F Jr J sd c τ := by
  intro t ot u Ls r hFr hr0 p hp
  obtain ⟨p₀, hp₀, v, hv, -, hr⟩ := hFr.head
  have hqv : r.2.2 = v.2.2 := congrArg Prod.snd hr
  have hq1 : r.2.2 = p₀.1.2.2.2 := by
    rcases hv with rfl | ⟨-, -, hst⟩
    · exact hqv
    · exact hqv.trans (estep_q hst)
  have hp₀L : p₀ ∈ Ls := List.mem_of_mem_head? hp₀
  have hR₀ := hFr.rounds.rounds p₀.1 (List.mem_map_of_mem hp₀L)
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)
  have hu : u.2.1.out.dom = ∅ := by
    rw [← proof_frel_rest_out hR₀.rel]
    have h1 : p₀.1.2.2.2.1.out = FMap.empty := by
      have h2 := hr0
      rw [hq1] at h2
      exact h2
    rw [h1]
    rfl
  refine FMap.ext_val (funext fun a => ?_)
  cases ho : p.1.2.2.2.1.out.val a with
  | none => rfl
  | some e =>
    have ha : a ∈ u.2.1.out.dom := by
      rw [← proof_frel_rest_out hR.rel]
      exact FMap.mem_dom_of_eq_some ho
    rw [hu] at ha
    exact absurd ha (Finset.notMem_empty a)

theorem proof_s4RdJrOk : S4RdJrOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro _ t ot u Ls r hFr p hp s z g hs
  have hR := hFr.rounds.rounds p.1 (List.mem_map_of_mem hp)
  rw [proof_frel_out_none hR.rel s] at hs
  cases hs

end

end SSA.V7f394f5c.SC.Pool
