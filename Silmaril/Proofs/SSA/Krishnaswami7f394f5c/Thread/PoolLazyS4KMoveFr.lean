module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KBegin.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCopyEnv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSafe.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveFr
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs)
open _root_.SSA.V76b54c82.SC.Pool (RdL mh_rsThr_stop)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_mf_link_mv (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hpriv : ∀ a ∈ O.r.2.2.1.pool.dom, a ≠ t → O.θ a ∈ O.x.priv)
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml), O.r.2.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀))
    (hm : MFMvRd M sem E F c Jr K e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLMv own K O O' ∧
      OLOk M sem own G F c τ Jr t e' O' := by
  obtain ⟨he, D, σr, σr', q, q', B, N, lb, z, acc, hr, rfl, hF, hmv, hMv, hfit, hd, hK, hopq, hJ,
    ho, hkp, ho'⟩ := hm
  have hW := hok.fwd.toFwdAtW
  rw [hr] at hW
  refine hlink H t e e' O D σr σr' q q' B N lb z acc K hK hok he hr hF hmv hMv hfit hd hopq ?_ ?_
    hJ ho hkp ho'
  · intro l₀ hl hbs
    exact copyEnvOk (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
      (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x D σr σr' q q' B N lb l₀ acc O.l hW hne hMv
      hfit hl hbs
  · intro a p hrs hlb
    subst hlb
    obtain ⟨κ, hκ⟩ := mh_rsThr_stop hrs
    have ha : a ∈ O.r.2.2.1.pool.dom := by
      rw [hr]
      exact FMap.mem_dom_of_eq_some hκ
    by_cases hat : a = t
    · subst hat
      exact absurd (by rw [hr]; exact hκ) (hns κ p)
    · exact hpriv a ha hat

theorem proof_mf_link_E (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hpriv : ∀ a ∈ O.r.2.2.1.pool.dom, a ≠ t → O.θ a ∈ O.x.priv)
    (hns : ∀ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p₀ : Part 𝔸 W Fml), O.r.2.2.1.pool.val t ≠ some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₀))
    (hm : MFMvRd M sem E F c Jr (MFKE M sem E F c) e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLMvE own O O' ∧
      OLOk M sem own G F c τ Jr t e' O' := by
  obtain ⟨he, D, σr, σr', q, q', B, N, lb, z, acc, hr, hr', hF, hmv, hMv, hfit, hd, hK, hopq, hJ,
    ho, hkp, ho'⟩ := hm
  have hW := hok.fwd.toFwdAtW
  rw [hr] at hW
  obtain ⟨l₀, hl, hbs⟩ := hK
  have hcopy : CopyKept O.θ O.pre O.x σr σr' :=
    copyEnvOk (Env.roundEnv M sem E F) own G (roundRs G c τ Jr) (roundF M sem E F)
      (Sum.map id τ) (Tree.go c) O.θ O.pre O.gh O.x D σr σr' q q' B N lb l₀ acc O.l hW hne hMv
      hfit hl hbs
  exact proof_mf_link_mv hlink H (K := fun σr σr' q B N lb acc q' =>
      (∃ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ ∧
        BsEnv sem (Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)) q B N l₀ acc q') ∧
      CopyKept O.θ O.pre O.x σr σr') hok hne hpriv hns
    ⟨he, D, σr, σr', q, q', B, N, lb, z, acc, hr, hr', hF, hmv, hMv, hfit, hd,
      ⟨⟨l₀, hl, hbs⟩, hcopy⟩, hopq, hJ, ho, hkp, ho'⟩

theorem proof_mf_link_st (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t s : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O)
    (hne : NoExp sem O.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part O.x.env) O.pre O.x)
    (hsafe : SafeActs M O.l.2.1) (hm : MFStRd M sem E F c s e e' O.r r') :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLSt own s O O' ∧
      OLOk M sem own G F c τ Jr t e' O' :=
  frLinkStOk H t s e e' O r' hok hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hne hsafe hm.2.2.2.2

theorem proof_mf_begs_fr {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls₁ : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (h0 : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (h : S4Begs M sem E own G F Jr J c τ sd t ot u r Ls Ls₁) :
    S4Fr M sem E own G F Jr J c τ sd t ot u Ls₁ r := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h'⟩
  · exact h0
  · exact h'.2

theorem proof_mf_ofFn_map {α γ δ : Type u} (Ps : List (α × δ)) (f : (i : ℕ) → i < Ps.length → γ)
    (g : γ → δ) (hf : ∀ i (hi : i < Ps.length), g (f i hi) = Ps[i].2) :
    (List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2)).map
      (fun p => (p.1, g p.2)) = Ps := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [hf i h2]

theorem proof_mf_ofFn_mem {α γ δ : Type u} (Ps : List (α × δ)) (f : (i : ℕ) → i < Ps.length → γ)
    (P : α × γ → Prop) (hf : ∀ i (hi : i < Ps.length), P (Ps[i].1, f i hi)) :
    ∀ p ∈ (List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2)), P p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [List.getElem_ofFn]
  exact hf i (by simpa using hi)

theorem proof_mf_rdDk_of_at {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x r l) :
    MFRdDk M sem E G F c τ Jr t Ls :=
  fun p hp => ⟨hI.i4 p hp, hI.restPrivR p hp⟩

theorem proof_s4MoveFrOk_of (h2 : MFRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (h3 : MFContRealOk sem M E own G Rs F Jr J J' sd c c' τ)
    (h4 : MFContLinkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls₁ θ pre gh x D σr σr' q q' B N lb z l acc hat hI hF hmv hMv hfit' hd hJ ho hkp
    ho' hrdy
  have hdk := proof_mf_rdDk_of_at hI
  have hFr₁ := hI.toS4Fr
  have hns := s4RdNoStopOk H t ot u Ls₁ _ hFr₁
  by_cases hc : ∃ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml), lb = .cont s zz p o
  ·
    obtain ⟨hct', p, rfl, e₁, e', r₁, r', hst, htbl, hmC, hnew⟩ := h3 H t ot u Ls₁ D σr σr' q q' B
      N lb z acc hFr₁ hF hmv hMv hfit' hd hJ ho hkp ho' hc
    have hp : p ∈ [p] := List.mem_singleton_self p
    obtain ⟨O', hO'r, hct, hok'⟩ := h4 H t p.1 e₁ e' p.2 r₁ r' (hFr₁.i1 p hp) (hdk p hp).1
      (s4SafeOk H t ot u [p] _ hFr₁ p hp) hst htbl hmC
    have he' : e'.1 = p.1.1 := hmC.1.trans hst.1
    rcases hnew with hfr | ⟨x', g, hret, hpn⟩
    · refine ⟨.cont, u, [(e', O')], hct', hfr _ (by simp [hO'r]) ?_,
        rfl, p, (e', O'), rfl, he', hct, Or.inl rfl⟩
      intro p' hp'
      rw [List.mem_singleton] at hp'
      subst hp'
      exact hok'
    · obtain ⟨pn, hR, hx, hpp, hD, ho, h12, hOS, hOL⟩ := frBeginOk H t ot u [p] _ hFr₁
        (s4TokOk sem M E own G F Jr J sd c τ t ot u [p] _ hFr₁) p hp x' g hret
      refine ⟨.cont, u, [(e', O'), pn], hct', hpn pn hR hx hpp hD h12 hOS _ (by simp [hO'r]) ?_,
        rfl, p, (e', O'), rfl, he', hct, Or.inr ⟨pn, rfl, hOS, hOL.fwd, x', g, hret, hx, hpp, hD,
          ho⟩⟩
      intro p' hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact hok'
      · exact hOL
  · have hnc : ∀ (s : 𝔸) (zz : Y ⊕ A) (p : Part 𝔸 W Fml) (o : Option Fml),
        lb ≠ .cont s zz p o := fun s zz p o h => hc ⟨s, zz, p, o, h⟩
    obtain ⟨kd, u', Ps, hkd, hel, hfr⟩ := h2 H t ot u Ls₁ D σr σr' q q' B N lb z acc hFr₁ hrdy
      hF hmv hMv hfit' hd hJ ho hkp ho' hnc
    refine ⟨kd, u', ?_⟩
    cases kd with
    | thr s n =>
      obtain ⟨hn, hstep, hlen, hsn, hall⟩ := hel
      have hex : ∀ (i : ℕ) (hi : i < Ps.length), ∃ O' : OLRd M sem E G F c τ Jr,
          Ps[i].1.1 = (Ls₁[i]'(by omega)).1.1 ∧ O'.r = Ps[i].2 ∧
          OLOk M sem own G F c τ Jr t Ps[i].1 O' ∧
          (i < n → OLMvR own (Ls₁[i]'(by omega)).2 O') ∧
          (i = n → OLSt own s (Ls₁[i]'(by omega)).2 O') ∧
          (n < i → OLMvE own (Ls₁[i]'(by omega)).2 O') := by
        intro i hi
        have hi₁ : i < Ls₁.length := by omega
        have hp : Ls₁[i] ∈ Ls₁ := List.getElem_mem hi₁
        have hok := hFr₁.i1 _ hp
        obtain ⟨hlt, heq, hgt⟩ := hall i hi₁ hi
        rcases lt_trichotomy i n with h | rfl | h
        · obtain ⟨O', hr, hmR, hok'⟩ :=
            proof_mf_link_mv hlink H hok (hdk _ hp).1 (hdk _ hp).2 (hns _ hp) (hlt h)
          exact ⟨O', (hlt h).1, hr, hok', fun _ => hmR, fun h' => absurd h' (ne_of_lt h),
            fun h' => absurd h (not_lt.2 h'.le)⟩
        · obtain ⟨O', hr, hmS, hok'⟩ := proof_mf_link_st H hok (hdk _ hp).1
            (s4SafeOk H t ot u Ls₁ _ hFr₁ _ hp) (heq rfl)
          exact ⟨O', (heq rfl).1, hr, hok', fun h' => absurd h' (lt_irrefl _), fun _ => hmS,
            fun h' => absurd h' (lt_irrefl _)⟩
        · obtain ⟨O', hr, hmE, hok'⟩ :=
            proof_mf_link_E hlink H hok (hdk _ hp).1 (hdk _ hp).2 (hns _ hp) (hgt h)
          exact ⟨O', (hgt h).1, hr, hok', fun h' => absurd h (not_lt.2 h'.le),
            fun h' => absurd h' (ne_of_gt h), fun _ => hmE⟩
      choose f hf using hex
      refine ⟨List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2), hkd,
        hfr _ (proof_mf_ofFn_map Ps f (fun O => O.r) fun i hi => (hf i hi).2.1)
          (proof_mf_ofFn_mem Ps f _ fun i hi => (hf i hi).2.2.1), ?_⟩
      refine ⟨hn, hstep, by simp [hlen], hsn, fun i h h' => ?_⟩
      have hiP : i < Ps.length := by simpa using h'
      simp only [List.getElem_ofFn]
      obtain ⟨hq, -, -, hR, hS, hE⟩ := hf i hiP
      exact ⟨hq, hR, hS, hE⟩
    | env =>
      obtain ⟨hmvu, hlen, hall⟩ := hel
      have hex : ∀ (i : ℕ) (hi : i < Ps.length), ∃ O' : OLRd M sem E G F c τ Jr,
          Ps[i].1.1 = (Ls₁[i]'(by omega)).1.1 ∧ O'.r = Ps[i].2 ∧
          OLOk M sem own G F c τ Jr t Ps[i].1 O' ∧
          OLMvE own (Ls₁[i]'(by omega)).2 O' := by
        intro i hi
        have hi₁ : i < Ls₁.length := by omega
        have hp : Ls₁[i] ∈ Ls₁ := List.getElem_mem hi₁
        obtain ⟨O', hr, hmE, hok'⟩ := proof_mf_link_E hlink H (hFr₁.i1 _ hp) (hdk _ hp).1
          (hdk _ hp).2 (hns _ hp) (hall i hi₁ hi)
        exact ⟨O', (hall i hi₁ hi).1, hr, hok', hmE⟩
      choose f hf using hex
      refine ⟨List.ofFn fun j : Fin Ps.length => (Ps[j.1].1, f j.1 j.2), hkd,
        hfr _ (proof_mf_ofFn_map Ps f (fun O => O.r) fun i hi => (hf i hi).2.1)
          (proof_mf_ofFn_mem Ps f _ fun i hi => (hf i hi).2.2.1), ?_⟩
      refine ⟨hmvu, by simp [hlen], fun i h h' => ?_⟩
      have hiP : i < Ps.length := by simpa using h'
      simp only [List.getElem_ofFn]
      exact ⟨(hf i hiP).1, (hf i hiP).2.2.2⟩
    | ret => exact (hel : False).elim
    | cont => exact (hel : False).elim
    | begin => exact (hel : False).elim

theorem proof_mf_contLinkOk_of (hret : MFRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hlink : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ) :
    MFContLinkOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t e e₁ e' O r₁ r' hok hne hsafe hst htbl hmC
  obtain ⟨O₁, hO₁r, hSt, hlz, hok₁⟩ := hret H t e e₁ O r₁ hok hne hsafe hst htbl
  obtain ⟨he', D, σr, σr', q, q', B, N, lb, z, acc, hr, rfl, hF, hmv, hMv, hfit, hd, hK, hopq, hJ,
    ho, hkp, ho'⟩ := hmC
  obtain ⟨O', hO'r, hmvC, hok'⟩ := hlink H t e₁ e' O₁ D σr σr' q q' B N lb z acc
    (MFKC M sem E F c t) hK hok₁ he' (hO₁r.trans hr) hF hmv hMv hfit hd hopq
    (fun l₀ hl _ => by
      obtain ⟨zz, p, o, rfl⟩ := hK
      cases hl with
      | cont _ _ _ h => exact (h : False).elim)
    (fun a p _ hlb => by
      obtain ⟨zz, p', o, rfl⟩ := hK
      cases hlb)
    hJ ho hkp ho'
  refine ⟨O', hO'r, ⟨O₁, hSt, ?_, hlz, hmvC⟩, hok'⟩
  rw [hO₁r]
  exact htbl

end

end SSA.V7f394f5c.SC.Pool
