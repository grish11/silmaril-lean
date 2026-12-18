module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdEnvNodeOldGA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdEnvNodeOldGB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem proof_fog_tok_eq {g : Part 𝔸 W Fml} {a : 𝔸} {Q Q' : Fml} (h1 : Sub (runTok W a Q) g)
    (h2 : Sub (runTok W a Q') g) : Q = Q' := by
  have e := (runTok_sub h1).symm.trans (runTok_sub h2)
  exact congrArg Excl.val (Option.some.inj e)

theorem proof_fog_tok_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.2.2.dom)
    (hb : n ∈ b.2.2.2.dom) : False := by
  have h1 := FMap.join_iff.1 (part_join_iff.1 h).2.2.2 n
  obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 ha
  obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 hb
  rw [hx, hy] at h1
  obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
  exact Excl.not_cjoin hc

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_fog_tkn_strip (P : Finset 𝔸) (g : Part 𝔸 W Fml) : tkn g ⊆ tkn (stripTok P g) ∪ P := by
  intro a ha
  by_cases hP : a ∈ P
  · exact Finset.mem_union_right _ hP
  · refine Finset.mem_union_left _ ?_
    simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    tauto

theorem proof_fog_stop_dec {gL gL' g g' R g₁r pq : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T₀ T₀' : Tbl 𝔸 W Fml}
    (hR : Join gL R g) (hR' : Join gL' R g') (hok : EAct sem T₀ gL (.stop a pq) T₀' gL')
    (hj : Join g₁r (runTok W a Q) g) (hj2 : Join pq g' g₁r) :
    ∃ g₁, Join g₁ (runTok W a Q) gL ∧ Join pq gL' g₁ := by
  have hsubQ : Sub (runTok W a Q) g := Sub.of_join_right hj
  cases hok with
  | node hl _ => exact hl.elim
  | stop _ Q₀ _ hjs _ hT =>
    cases hT with
    | stop _ _ _ _ _ hjq =>
      have hQ : Q₀ = Q :=
        proof_fog_tok_eq (Sub.trans (Sub.of_join_right hjs) (Sub.of_join_left hR)) hsubQ
      subst hQ
      exact ⟨_, hjs, hjq⟩
  | gone _ Q₀ _ hjg _ _ =>
    have hQ : Q₀ = Q :=
      proof_fog_tok_eq (Sub.trans (Sub.of_join_right hjg) (Sub.of_join_left hR)) hsubQ
    subst hQ
    obtain ⟨bc, hbc, hrbc⟩ := join_assoc (join_comm hjg) hR
    have e1 := join_func hbc hR'
    subst e1
    have e2 := join_cancel hj (join_comm hrbc)
    subst e2
    have e3 : pq = emp := join_cancel hj2 (join_comm (join_emp _))
    subst e3
    exact ⟨_, hjg, join_comm (join_emp _)⟩

theorem proof_fog_gone_dec {gL gL' g g' R pq : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T₀ T₀' : Tbl 𝔸 W Fml}
    (hR : Join gL R g) (hR' : Join gL' R g') (hok : EAct sem T₀ gL (.stop a pq) T₀' gL')
    (hj : Join g' (runTok W a Q) g) :
    Join gL' (runTok W a Q) gL := by
  have hsubQ : Sub (runTok W a Q) g := Sub.of_join_right hj
  cases hok with
  | node hl _ => exact hl.elim
  | stop _ Q₀ _ hjs _ hT =>
    cases hT with
    | stop _ _ _ _ _ hjq =>
      have hQ : Q₀ = Q :=
        proof_fog_tok_eq (Sub.trans (Sub.of_join_right hjs) (Sub.of_join_left hR)) hsubQ
      subst hQ
      obtain ⟨u, hu, hru⟩ := join_assoc (join_comm hjs) hR
      obtain ⟨v, hv, hpv⟩ := join_assoc hjq hu
      have e1 := join_func hv hR'
      subst e1
      have e2 := join_cancel (join_comm hru) hj
      subst e2
      have e3 : pq = emp := join_cancel hpv (join_comm (join_emp _))
      subst e3
      have e4 := join_func hjq (join_comm (join_emp _))
      subst e4
      exact hjs
  | gone _ Q₀ _ hjg _ _ =>
    have hQ : Q₀ = Q :=
      proof_fog_tok_eq (Sub.trans (Sub.of_join_right hjg) (Sub.of_join_left hR)) hsubQ
    subst hQ
    exact hjg

end

end SSA.V76b54c82.SC.Pool
