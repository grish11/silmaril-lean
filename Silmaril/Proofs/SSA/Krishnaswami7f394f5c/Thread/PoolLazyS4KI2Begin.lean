module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2Begin.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Begin.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2Begin
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Step.eq_ret tk)
open _root_.SSA.V15c66f83.SC.Pool (RoundPool.out_empty)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OLStartAt PreLink RdL S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_i2b_move_out {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} [Nominal 𝔸 X] {σ σ' : Cfg 𝔸 S W Fml X}
    {g g' : Part 𝔸 W Fml} {lz : MvLbl 𝔸 W Fml X} (h : Move sem σ g lz σ' g') {k : 𝔸} {y : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} (ho : σ.out.val k = some (y, p))
    (ht : σ.tok.val k = o) :
    lz = .cont k y p o ∨ (σ'.out.val k = some (y, p) ∧ σ'.tok.val k = o) := by
  cases lz with
  | quiet => cases h; exact Or.inr ⟨ho, ht⟩
  | node l => cases h; exact Or.inr ⟨ho, ht⟩
  | cont s y₁ p₁ o₁ =>
    obtain ⟨hs, rfl, -, rfl⟩ := Move.cont_inv h
    by_cases hks : s = k
    · subst hks
      rw [ho] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact Or.inl (by rw [ht])
    · refine Or.inr ⟨?_, ?_⟩
      · show (σ.out.erase s).val k = _
        rw [FMap.val_erase_of_ne _ (Ne.symm hks)]
        exact ho
      · show (σ.tok.erase s).val k = _
        rw [FMap.val_erase_of_ne _ (Ne.symm hks)]
        exact ht

theorem proof_i2b_chain {X α : Type u} [Nominal 𝔸 X] (f : α → Cfg 𝔸 S W Fml X) (sn : Finset 𝔸)
    {R : α → α → Prop}
    (hR : ∀ a b, R a b → ∃ (lz : MvLbl 𝔸 W Fml X) (g g' : Part 𝔸 W Fml),
      Move sem (f a) g lz (f b) g' ∧ lz.names ⊆ sn)
    {a b : α} (hab : Relation.ReflTransGen R a b) {k : 𝔸} {y : X} {p : Part 𝔸 W Fml}
    {o : Option Fml} (ho : (f a).out.val k = some (y, p)) (ht : (f a).tok.val k = o)
    (hb : (f b).out.val k = none) :
    (MvLbl.cont k y p o : MvLbl 𝔸 W Fml X).names ⊆ sn := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => rw [ho] at hb; cases hb
  | head hac _ ih =>
    obtain ⟨lz, g, g', hm, hs⟩ := hR _ _ hac
    rcases proof_i2b_move_out hm ho ht with rfl | ⟨ho', ht'⟩
    · exact hs
    · exact ih ho' ht'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs₀ : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F₀ : E₀.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_i2b_pre_nil_of_out {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (h : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (ho : r.2.1.out ≠ FMap.empty) : ∀ b ∈ pre, False := by
  intro b hb
  have hw := h.proph.wait b hb
  rcases h.phase with ⟨-, g, sn, hx, -⟩ | ⟨-, hout, -⟩
  · rw [hx] at hw
    exact Finset.notMem_empty _ hw
  · exact ho hout

theorem proof_i2b_out_of_pre {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (h : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    {b : 𝔸 × 𝔸} (hb : b ∈ pre) : r.2.1.out = FMap.empty := by
  by_contra ho
  exact proof_i2b_pre_nil_of_out h ho b hb

theorem proof_i2b_new_given
    (hT : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z : Y ⊕ A,
      Sum.map id τ (π • z) = π • Sum.map id τ z)
    {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E₀ F₀ (Tree.go c)).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q}
    (hf : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (hf' : FwdAtW M sem E₀ own G Rs₀ F₀ (Sum.map id τ) (Tree.go c) θ' pre' gh' x' r' l')
    {st : Prop} {D : Finset 𝔸} (hlink : PreLink θ pre pre' st D l.1)
    (hag : ∀ a ∈ D, θ a ∈ l.1 → θ' a = θ a)
    (hch : Relation.ReflTransGen
      (fun a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q =>
        ∃ (lz : MvLbl 𝔸 W Fml (Y ⊕ A')) (g g' : Part 𝔸 W Fml),
          Move sem a.2.1 g lz b.2.1 g' ∧ lz.names ⊆ x'.seen) l l')
    {t : 𝔸} {y : Y ⊕ A} {rp : Part 𝔸 W Fml} {o : Option Fml}
    (hout : r.2.1.out.val t = some (y, rp)) (htok : r.2.1.tok.val t = o) :
    ∀ b ∈ pre',
      θ'⁻¹ b.2 ∉ (MvLbl.cont t (Sum.map id τ y) rp o : MvLbl 𝔸 W Fml (Y ⊕ A')).given := by
  intro b hb hn
  have hne : r.2.1.out ≠ FMap.empty := fun he => by
    rw [he] at hout
    cases hout
  rcases hlink b hb with hold | ⟨-, hbl, hbr⟩
  · exact proof_i2b_pre_nil_of_out hf hne b hold
  have e : θ' (θ⁻¹ b.2) = b.2 := by
    rw [hag _ hbr (by rw [FinPerm.apply_inv_self]; exact hbl), FinPerm.apply_inv_self]
  have hn' : θ'⁻¹ b.2 = θ⁻¹ b.2 := by
    have h := FinPerm.inv_apply_self θ' (θ⁻¹ b.2)
    rwa [e] at h
  have hlo : l.2.1.out.val (θ t) = some (Sum.map id τ (θ • y), θ • rp) := by
    rw [hf.round.out, Cfg.smul_out, FMap.smul_val_of_some θ hout]
    rfl
  have hlt : l.2.1.tok.val (θ t) = θ • o := by
    rw [hf.round.tok, ← htok, Cfg.smul_tok_val]
  have hend : l'.2.1.out.val (θ t) = none := by
    rw [hf'.round.out, Cfg.smul_out, proof_i2b_out_of_pre hf' hb, FMap.smul_empty]
    rfl
  have hsub := proof_i2b_chain
    (fun a : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E₀ G Rs₀ F₀).Q => a.2.1)
    x'.seen (fun a b h => h) hch hlo hlt hend
  apply hf'.proph.seen b hb
  apply hsub
  rw [hT θ hf.fixG y]
  show b.2 ∈ (MvLbl.cont (θ t) (θ • Sum.map id τ y) (θ • rp) (θ • o) :
    MvLbl 𝔸 W Fml (Y ⊕ A')).given
  rw [cg_given_cont, ← hn']
  exact hn

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i2b_ties {kd : S4K 𝔸} {t : 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' L₀ : List (RdL M sem E G F c τ Jr)} {p p' pn : RdL M sem E G F c τ Jr}
    (hel : S4El own t kd u u' Ls Ls') (hLs : Ls = L₀ ++ [p]) (hLs' : Ls' = L₀ ++ [p', pn]) :
    u' = u ∧ (kd = .cont → L₀ = []) ∧ ∃ (x₀ : A) (rp : Part 𝔸 W Fml),
      p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x₀), rp) ∧ pn.1.1.x = x₀ ∧
      pn.1.1.p = rp ∧ pn.1.1.D = u.1 ∧ pn.1.1.o = p.1.2.2.1.tok.val t := by
  have hlen : Ls'.length = Ls.length + 1 := by rw [hLs, hLs']; simp
  cases kd with
  | ret =>
    obtain ⟨-, h⟩ := hel
    rw [h] at hlen
    omega
  | thr s n =>
    obtain ⟨-, -, h, -⟩ := hel
    omega
  | env =>
    obtain ⟨-, h, -⟩ := hel
    omega
  | cont =>
    obtain ⟨hu, p₀, p₀', h0, -, -, hor⟩ := hel
    rw [hLs] at h0
    obtain ⟨rfl, h1⟩ := List.append_inj' (s₂ := []) h0 rfl
    simp only [List.cons.injEq, and_true] at h1
    subst h1
    rcases hor with h | ⟨pn₀, h, -, -, x₀, rp, hret, hx, hrp, hD, ho⟩
    · rw [h, hLs] at hlen
      simp at hlen
    · rw [hLs'] at h
      simp only [List.nil_append, List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hu, fun _ => rfl, x₀, rp, hret, hx, hrp, hD, ho⟩
  | begin =>
    obtain ⟨hu, L₁, p₀, p₀', -, h0, -, -, hor⟩ := hel
    rw [hLs] at h0
    obtain ⟨rfl, h1⟩ := List.append_inj' h0 rfl
    simp only [List.cons.injEq, and_true] at h1
    subst h1
    rcases hor with h | ⟨pn₀, h, -, -, x₀, rp, hret, hx, hrp, hD, ho⟩
    · rw [h, hLs] at hlen
      simp at hlen
    · rw [hLs'] at h
      obtain ⟨-, h2⟩ := List.append_inj' h rfl
      simp only [List.cons.injEq, and_true] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨hu, (fun h => nomatch h), x₀, rp, hret, hx, hrp, hD, ho⟩

theorem proof_i2b_stage_out {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {p : RdL M sem E G F c τ Jr}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) (hLs : Ls = [p]) {x₀ : A}
    {rp : Part 𝔸 W Fml} (hret : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x₀), rp))
    {zz : Y ⊕ A} {pp : Part 𝔸 W Fml} (hout : r.2.1.out.val t = some (zz, pp)) :
    zz = Sum.inr x₀ ∧ pp = rp ∧ r.2.1.tok.val t = p.1.2.2.1.tok.val t := by
  subst hLs
  obtain ⟨p₀, hp₀, v, hv, -, hrv⟩ := hFr.head
  have e₀ : p = p₀ := Option.some.inj hp₀
  cases e₀
  have hRA := hFr.rounds.rounds p.1 (List.mem_map_of_mem (List.mem_singleton_self _))
  obtain ⟨ρ₁, hP, -⟩ := hRA.rel
  have hoe : p.1.2.2.1.out.dom = ∅ := hP.out_empty
  have hσr : r.2.1 = v.2.1 := congrArg Prod.fst hrv
  rw [hσr] at hout ⊢
  rcases hv with hv | ⟨-, -, hst⟩
  · exfalso
    subst hv
    have hm : t ∈ p.1.2.2.1.out.dom := FMap.mem_dom_of_eq_some hout
    rw [hoe] at hm
    exact Finset.notMem_empty _ hm
  · generalize hw : p.1.2 = w at hst hoe hret ⊢
    cases hst with
    | @mk D₀ σ₀ σ₁ q₀ s₀ B₀ N₀ z₀ hF₀ hs₀ hd₀ =>
      simp only at hoe hret hout ⊢
      by_cases hss : s₀ = t
      · subst hss
        obtain ⟨-, rfl⟩ := Step.eq_ret hs₀ hret
        have e : some (Sum.inr x₀, rp) = some (zz, pp) := by
          rw [← hout]; simp [Cfg.putOut]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨rfl, rfl, rfl⟩
      · exfalso
        have h1 : σ₀.out.val t = some (zz, pp) := by
          by_cases hr0 : ∃ (x' : Y ⊕ A) (p' : Part 𝔸 W Fml),
              σ₀.pool.val s₀ = some (Tree.ret x', p')
          · obtain ⟨x', p', hx⟩ := hr0
            obtain ⟨-, rfl⟩ := Step.eq_ret hs₀ hx
            rw [← hout]
            simp [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ (Ne.symm hss)]
          · have e := Step.out_eq hs₀ (fun x' p' h => hr0 ⟨x', p', h⟩)
            rw [← e]
            exact hout
        have hm : t ∈ σ₀.out.dom := FMap.mem_dom_of_eq_some h1
        rw [hoe] at hm
        exact Finset.notMem_empty _ hm

theorem proof_i2b_start (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {pn : RdL M sem E G F c τ Jr}
    {x₀ : A} {rp : Part 𝔸 W Fml} {tk : Option Fml} (hst : OLStartAt t pn.1.1 pn.2)
    (hx : pn.1.1.x = x₀) (hpx : pn.1.1.p = rp) (hD : pn.1.1.D = u.1) (ho : pn.1.1.o = tk)
    {n : 𝔸} (hsd : n ∉ sd)
    (hng : n ∉ (MvLbl.cont t (Sum.inr (τ x₀) : Y ⊕ A') rp tk : MvLbl 𝔸 W Fml (Y ⊕ A')).given)
    (hnu : n ∈ u.1) : NotGiven M sem G F c c' τ Jr t pn.1 pn.2 n := by
  change n ∉ {t} ∪ (supp (Sum.inr (τ x₀) : Y ⊕ A') ∪ (supp rp ∪ supp tk)) at hng
  simp only [Finset.mem_union, Finset.mem_singleton, not_or,
    i3b_supp_inr] at hng
  obtain ⟨hnt, hnx, hnr, hno⟩ := hng
  have hcs' := H.unif.hcs'
  refine ⟨sd ∪ supp (τ x₀) ∪ supp rp ∪ {t} ∪ supp tk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ
    rw [hx, hcs' π (fun a ha => hπ a (by simp [ha])) (τ x₀),
      smul_eq_of_fixes_supp (fun a ha => hπ a (by simp [ha]))]
  · rw [hpx]
    intro a ha
    simp [ha]
  · simp
  · rw [ho]
    intro a ha
    simp [ha]
  · simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨⟨⟨hsd, hnx⟩, hnr⟩, hnt⟩, hno⟩
  · rw [hD]
    exact hnu
  · rw [← hst.lz]
    exact Relation.ReflTransGen.refl

theorem proof_i2BeginOk (hK : I2StageKnOk M sem E own G Rs F Jr J J' sd c c' τ) :
    I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx L₀ p p' pn hLs hLs' he hct
    hpn hpnF n hn
  obtain ⟨hu, hL0, x₀, rp, hret, hx, hrp, hD, ho⟩ := proof_i2b_ties ctx.el hLs hLs'
  have H := ctx.hyp
  have hFr := ctx.inv.toS4Fr
  have hFr' : S4Fr M sem E own G F Jr J c τ sd t ot u Ls' r' := hu ▸ ctx.fr'
  have hpL : p ∈ Ls := by rw [hLs]; simp
  rcases hn with ⟨hsd, hN⟩ | ⟨b, hb, rfl⟩ | ⟨hkc, b, hb, rfl⟩
  ·
    exact i3BeginOk H t ot u Ls Ls' r r' L₀ p p' pn hFr hFr' hLs hLs' he hct hpn hpnF x₀ rp
      hret hx hrp hD (Or.inr ho) n hsd hN
  ·
    have hp'L : p' ∈ Ls' := by rw [hLs']; simp
    have hO := hFr.i1 p hpL
    have hO' := hFr'.i1 p' hp'L
    have hsd : p'.2.θ⁻¹ b.2 ∉ sd := i2b_pre_notSd hO'.fwd.toFwdAtW hFr.sdG b hb
    have hnu : p'.2.θ⁻¹ b.2 ∈ u.1 :=
      (s4DGrowOk sem M E own G F Jr J sd c τ t ot u Ls' r' hFr' p' hp'L).2 (hO'.preKn b hb).2
    obtain ⟨O₁, hS1, -, -, hC⟩ := hct

    obtain ⟨-, -, -, -, -, -, hr21, -⟩ := hO.real
    obtain ⟨B₁, N₁, z₁, -, hs1, -⟩ := hS1.real
    rw [hr21] at hs1
    obtain ⟨-, hσ1⟩ := Step.eq_ret hs1 hret
    have hout : O₁.r.2.1.out.val t = some (Sum.inr x₀, rp) := by
      rw [hσ1]; simp [Cfg.putOut]
    have htok : O₁.r.2.1.tok.val t = p.1.2.2.1.tok.val t := by
      rw [hσ1]; rfl

    obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, -, -, -, -, -, -, -, -, hLz, hch,
      hrec⟩ := hC.mv
    have hch' : Relation.ReflTransGen
        (fun a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
            (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
              (roundF M sem E F)).Q =>
          ∃ (lz : MvLbl 𝔸 W Fml (Y ⊕ A')) (g g' : Part 𝔸 W Fml),
            Move sem a.2.1 g lz b.2.1 g' ∧ lz.names ⊆ p'.2.x.seen) O₁.l p'.2.l := by
      obtain ⟨⟨lz, hm, hs, -⟩, -, -⟩ := hLz
      refine Relation.ReflTransGen.head ⟨lz, _, _, hm, hs⟩ ?_
      exact i2_rtg_map Prod.fst (fun a b h => by
        obtain ⟨-, ⟨lz, hm, hs, -⟩, -, -⟩ := h
        exact ⟨lz, _, _, hm, hs⟩) hch
    have hng := proof_i2b_new_given (H.fwd.tEq) hC.fwd.toFwdAtW hC.fwd'.toFwdAtW (PreLink.mono_dr Finset.inter_subset_left hrec.link)
      (fun a ha => hC.θ a (by rw [hr]; exact ha)) hch' hout htok b hb
    exact proof_i2b_start H hpn hx hrp hD ho hsd hng hnu
  ·
    subst hkc
    have hLs1 : Ls = [p] := by rw [hLs, hL0 rfl]; rfl
    have hsd : θ'⁻¹ b.2 ∉ sd := i2b_pre_notSd ctx.fwd'.toFwdAtW hFr.sdG b hb
    have hnu : θ'⁻¹ b.2 ∈ u.1 := hK t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx b hb
    rcases ctx.st with ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, -, -, -, hMv, -, -, hKd, -, hLz, hch, hag,
          hrec⟩
    · cases h
    · rcases h with h | ⟨_, h⟩ <;> cases h
    · obtain ⟨zz, pp, o, rfl⟩ := hKd
      obtain ⟨hout, rfl, -, -⟩ := Move.cont_inv hMv
      have hσ : r.2.1 = σr := by rw [hr]
      rw [← hσ] at hout
      obtain ⟨rfl, rfl, htok⟩ := proof_i2b_stage_out hFr hLs1 hret hout
      have hch' : Relation.ReflTransGen
          (fun a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q =>
            ∃ (lz : MvLbl 𝔸 W Fml (Y ⊕ A')) (g g' : Part 𝔸 W Fml),
              Move sem a.2.1 g lz b.2.1 g' ∧ lz.names ⊆ x'.seen) l l' := by
        obtain ⟨⟨lz, hm, hs, -⟩, -, -⟩ := hLz
        refine Relation.ReflTransGen.head ⟨lz, _, _, hm, hs⟩ ?_
        exact i2_rtg_map id (fun a b h => by
          obtain ⟨-, ⟨lz, hm, hs, -⟩, -, -⟩ := h
          exact ⟨lz, _, _, hm, hs⟩) hch
      have hng := proof_i2b_new_given (H.fwd.tEq) ctx.fwd.toFwdAtW ctx.fwd'.toFwdAtW (PreLink.mono_dr Finset.inter_subset_left hrec.link) hag
        hch' hout htok b hb
      exact proof_i2b_start H hpn hx hrp hD ho hsd hng hnu

end

end SSA.V7f394f5c.SC.Pool
