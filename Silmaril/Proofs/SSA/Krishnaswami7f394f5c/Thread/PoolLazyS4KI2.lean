module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (PreKn PreKn.keep PreLink PreLink.refl RdL S4I2 S4I2k S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_i2_inv_eq {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {Dr Dl : Finset 𝔸}
    (h : PreKn θ pre Dr Dl) (hag : ∀ a ∈ Dr, θ a ∈ Dl → θ' a = θ a) :
    ∀ b ∈ pre, θ'⁻¹ b.2 = θ⁻¹ b.2 := fun b hb =>
  (PreKn.keep (start := False) h PreLink.refl hag (Finset.Subset.refl _)
    (Finset.Subset.refl _)).2 b hb hb

theorem proof_i2_start_nil {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hp : r.2.2.1.pool = FMap.empty) :
    ∀ b ∈ pre, False := by
  intro b hb
  have hw := h.proph.wait b hb
  rcases h.phase with ⟨-, g, sn, hx, -⟩ | ⟨hne, -⟩
  · rw [hx] at hw
    exact Finset.notMem_empty _ hw
  · exact hne hp

theorem proof_i2b_pre_notG {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) : ∀ b ∈ pre, b.2 ∉ G := by
  intro b hb hG
  rcases h.phase with ⟨-, g, sn, hx, -⟩ | ⟨-, -, hI⟩
  · have hw := h.proph.wait b hb
    rw [hx] at hw
    exact Finset.notMem_empty _ hw
  · obtain ⟨s, hGs, -, hss, -⟩ := hI.libFix
    exact h.proph.seen b hb (hss (hGs hG))

theorem proof_i2b_pre_notSd {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {sd : Finset 𝔸} (hsd : sd ⊆ G) :
    ∀ b ∈ pre, θ⁻¹ b.2 ∉ sd := by
  intro b hb hn
  have e := h.fixG _ (hsd hn)
  rw [FinPerm.apply_inv_self] at e
  exact proof_i2b_pre_notG h b hb (by rw [e]; exact hsd hn)

theorem proof_i2_bsEnv_pool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × L.Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem L a B N lb acc b) :
    b.1.pool = a.1.pool := by
  cases h <;> rfl

theorem proof_i2_bsThr_pool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × L.Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} (h : BsThr M sem L a B N lb b) :
    a.1.pool ≠ FMap.empty := by
  cases h with
  | @mk σ₂ _ _ _ _ s _ _ _ hs _ =>
    intro he
    have hm : s ∈ σ₂.pool.dom := by
      cases hs <;> exact FMap.mem_dom_of_eq_some (by assumption)
    change σ₂.pool = FMap.empty at he
    rw [he] at hm
    exact absurd hm (by simp [FMap.empty])

theorem proof_i2_link_pre {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸} {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    {q q' : (Env.goOn M sem E F d).Q} {D Dl : Finset 𝔸}
    (hl : PreLink θ pre pre' (q.1.pool = FMap.empty) D Dl)
    (hf : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l') (hr : r'.2.2 = q')
    (hq : q.1.pool = FMap.empty → q'.1.pool = FMap.empty) : ∀ b ∈ pre', b ∈ pre := by
  intro b hb
  rcases hl b hb with h | ⟨hs, -, -⟩
  · exact h
  · have hp : r'.2.2.1.pool = FMap.empty := by rw [hr]; exact hq hs
    exact (proof_i2_start_nil hf hp b hb).elim

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i2_mv_pre
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O')
    (hK : ∀ σr σr' q B N lb acc q', K σr σr' q B N lb acc q' →
      q.1.pool = FMap.empty → q'.1.pool = FMap.empty)
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hk', -, -, -, hrec⟩ :=
    h.mv
  have hpre := proof_i2_link_pre hrec.link (h.fwd' : OLRd.Fwd own O').toFwdAtW (by rw [hr'])
    (hK _ _ _ _ _ _ _ _ hk')
  intro b hb
  exact ⟨hpre b hb, proof_i2_inv_eq hk h.θ b (hpre b hb)⟩

theorem proof_i2_mvR_pre {O O' : OLRd M sem E G F c τ Jr} (h : OLMvR own O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_mv_pre h (fun _ _ q _ _ _ _ _ hK he => by
    obtain ⟨l₀, -, hb⟩ := hK
    exact ((proof_i2_bsThr_pool hb) he).elim) hk

theorem proof_i2_mvE_pre {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 :=
  proof_i2_mv_pre h (fun _ _ q _ _ _ _ _ hK he => by
    obtain ⟨⟨l₀, -, hb⟩, -⟩ := hK
    rw [proof_i2_bsEnv_pool hb]
    exact he) hk

theorem proof_i2_st_pre {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLSt own s O O')
    (hk : PreKn O.θ O.pre O.r.1 O.l.1) :
    ∀ b ∈ O'.pre, b ∈ O.pre ∧ O'.θ⁻¹ b.2 = O.θ⁻¹ b.2 := by
  intro b hb
  rw [h.pre] at hb
  exact ⟨hb, proof_i2_inv_eq hk h.θ b hb⟩

theorem proof_i2_stage_pre {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre'
      gh' x' r' l') (hkd : kd ≠ .cont) :
    ∀ b ∈ pre', b ∈ pre ∧ θ'⁻¹ b.2 = θ⁻¹ b.2 := by
  have hk : PreKn θ pre r.1 l.1 := ctx.inv.preKn
  rcases ctx.st with ⟨-, hθ, hpre, -, -, -⟩ | ⟨-, -, -, -, hpre, -, hag⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hK, -, -, -, hag, hrec⟩
  · subst hθ hpre
    exact fun b hb => ⟨hb, rfl⟩
  · subst hpre
    exact fun b hb => ⟨hb, proof_i2_inv_eq hk hag b hb⟩
  · subst hr hr'
    have hq : q.1.pool = FMap.empty → q'.1.pool = FMap.empty := by
      intro he
      cases kd with
      | thr s n =>
        obtain ⟨-, l₀, -, hb⟩ := hK
        exact ((proof_i2_bsThr_pool hb) he).elim
      | env =>
        obtain ⟨l₀, -, hb⟩ := hK
        rw [proof_i2_bsEnv_pool hb]
        exact he
      | cont => exact (hkd rfl).elim
      | ret => exact hK.elim
      | begin => exact hK.elim
    have hpre := proof_i2_link_pre hrec.link ctx.fwd'.toFwdAtW rfl hq
    intro b hb
    exact ⟨hpre b hb, proof_i2_inv_eq hk hag b (hpre b hb)⟩

theorem proof_i2_ct {t : 𝔸} {p p' : RdL M sem E G F c τ Jr} (h : OLCt own t p.2 p'.2)
    (he : p'.1.1 = p.1.1) {n : 𝔸} (hN : NotGiven M sem G F c c' τ Jr t p.1 p.2 n) :
    NotGiven M sem G F c c' τ Jr t p'.1 p'.2 n := by
  obtain ⟨O₁, hst, -, hlt, hmv⟩ := h
  have h1 : NotGiven M sem G F c c' τ Jr t p.1 O₁ n :=
    olNotGivenSt_of_dark hst rfl (stepDark_of_tbl n hlt) hN
  exact olNotGivenMvOk _ t p.1 p'.1 O₁ p'.2 hmv he n h1

theorem proof_i2_same {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {A' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    {τ : A → A'}
    {t : 𝔸} {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)}
    (hI2 : S4I2 M sem E G F Jr c c' τ t Ls) (hI2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (hst : ∀ b ∈ pre', b ∈ pre ∧ θ'⁻¹ b.2 = θ⁻¹ b.2) (hlen : Ls'.length = Ls.length)
    (hpre : ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length), ∀ b ∈ Ls'[i].2.pre,
      b ∈ Ls[i].2.pre ∧ Ls'[i].2.θ⁻¹ b.2 = Ls[i].2.θ⁻¹ b.2)
    (hkeep : ∀ (i : ℕ) (h : i < Ls.length) (h' : i < Ls'.length) (n : 𝔸),
      ((∃ (j : ℕ) (hj : j < i), ∃ b ∈ (Ls'[j]'(by omega)).2.pre,
          n = (Ls[j]'(by omega)).2.θ⁻¹ b.2) ∨ (0 < i ∧ ∃ b ∈ pre', n = θ⁻¹ b.2)) →
      NotGiven M sem G F c c' τ Jr t Ls[i].1 Ls[i].2 n →
      NotGiven M sem G F c c' τ Jr t Ls'[i].1 Ls'[i].2 n) :
    S4I2 M sem E G F Jr c c' τ t Ls' ∧ S4I2k M sem E G F Jr c c' τ t θ' pre' Ls'.tail := by
  have hI2' := List.pairwise_iff_getElem.mp hI2
  refine ⟨List.pairwise_iff_getElem.mpr fun j i hj' hi' hji b hb => ?_, fun pi hpi b hb => ?_⟩
  · have hj : j < Ls.length := by omega
    have hi : i < Ls.length := by omega
    obtain ⟨hb0, heq⟩ := hpre j hj hj' b hb
    rw [heq]
    exact hkeep i hi hi' _ (Or.inl ⟨j, hji, b, hb, rfl⟩) (hI2' j i hj hi hji b hb0)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpi
    rw [List.length_tail] at hk
    have hi' : k + 1 < Ls'.length := by omega
    have hi : k + 1 < Ls.length := by omega
    obtain ⟨hb0, heq⟩ := hst b hb
    rw [heq, List.getElem_tail]
    have hm : Ls[k + 1] ∈ Ls.tail := by
      rw [← List.getElem_tail (by rw [List.length_tail]; omega)]
      exact List.getElem_mem _
    exact hkeep (k + 1) hi hi' _ (Or.inr ⟨by omega, b, hb, rfl⟩) (hI2k _ hm b hb0)

theorem proof_s4DkI2Ok_of (hD : I2DarkOk sem M E own G Rs F Jr J J' sd c c' τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hI2 := ctx.inv.i2
  have hI2k := ctx.inv.i2k
  have hpk : ∀ p ∈ Ls, PreKn p.2.θ p.2.pre p.2.r.1 p.2.l.1 := fun p hp => (ctx.inv.i1 p hp).preKn
  have hel := ctx.el
  cases kd with
  | ret =>
    obtain ⟨-, rfl⟩ := hel
    have hst := proof_i2_stage_pre ctx (by simp)
    refine ⟨hI2, fun pi hpi b hb => ?_⟩
    rw [(hst b hb).2]
    exact hI2k pi hpi b (hst b hb).1
  | env =>
    obtain ⟨-, hlen, hlk⟩ := hel
    refine proof_i2_same hI2 hI2k (proof_i2_stage_pre ctx (by simp)) hlen
      (fun i h h' => proof_i2_mvE_pre (hlk i h h').2 (hpk _ (List.getElem_mem _)))
      (fun i h h' n _ hN => ?_)
    exact olNotGivenMvOk _ t _ _ _ _ (hlk i h h').2 (hlk i h h').1 n hN
  | thr s n₀ =>
    obtain ⟨h0, -, hlen, -, hlk⟩ := hel
    have h0' : n₀ < Ls'.length := by omega
    refine proof_i2_same hI2 hI2k (proof_i2_stage_pre ctx (by simp)) hlen (fun i h h' => ?_)
      (fun i h h' n hn hN => ?_)
    · obtain ⟨-, hR, hS, hE⟩ := hlk i h h'
      rcases lt_trichotomy i n₀ with hi | rfl | hi
      · exact proof_i2_mvR_pre (hR hi) (hpk _ (List.getElem_mem _))
      · exact proof_i2_st_pre (hS rfl) (hpk _ (List.getElem_mem _))
      · exact proof_i2_mvE_pre (hE hi) (hpk _ (List.getElem_mem _))
    · obtain ⟨he, hR, hS, hE⟩ := hlk i h h'
      rcases lt_trichotomy i n₀ with hi | rfl | hi
      · exact olNotGivenMvOk _ t _ _ _ _ (hR hi) he n hN
      · exact olNotGivenSt_of_dark (hS rfl) he
          (hD s i t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx h h' n hn) hN
      · exact olNotGivenMvOk _ t _ _ _ _ (hE hi) he n hN
  | cont =>
    obtain ⟨-, p, p', rfl, he, hct, hLs'⟩ := hel
    rcases hLs' with rfl | ⟨pn, rfl, hpn, hpnF, -⟩
    · exact ⟨List.pairwise_singleton _ _, fun pi hpi => by simp at hpi⟩
    · have hB' := hB .cont t ot u u' [p] [p', pn] θ pre gh x r l θ' pre' gh' x' r' l' ctx [] p p'
        pn rfl rfl he hct hpn hpnF
      refine ⟨List.pairwise_pair.mpr fun b hb => hB' _ (Or.inr (Or.inl ⟨b, hb, rfl⟩)),
        fun pi hpi b hb => ?_⟩
      simp only [List.tail_cons, List.mem_singleton] at hpi
      subst hpi
      exact hB' _ (Or.inr (Or.inr ⟨rfl, b, hb, rfl⟩))
  | begin =>
    obtain ⟨-, L₀, p, p', hL₀, rfl, he, hct, hLs'⟩ := hel
    have hst := proof_i2_stage_pre ctx (by simp)
    unfold S4I2 at hI2
    rw [List.pairwise_append] at hI2
    obtain ⟨hL, -, hLp⟩ := hI2
    have hLp' : ∀ a ∈ L₀, ∀ b ∈ a.2.pre,
        NotGiven M sem G F c c' τ Jr t p'.1 p'.2 (a.2.θ⁻¹ b.2) := fun a ha b hb =>
      proof_i2_ct hct he (hLp a ha p (List.mem_singleton_self _) b hb)
    obtain ⟨a₀, L₁, rfl⟩ := List.exists_cons_of_ne_nil hL₀
    have hk1 : ∀ pi ∈ L₁ ++ [p], ∀ b ∈ pre,
        NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (θ⁻¹ b.2) := hI2k
    have hI2a : S4I2 M sem E G F Jr c c' τ t ((a₀ :: L₁) ++ [p']) :=
      List.pairwise_append.mpr ⟨hL, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton] at hb
        subst hb
        exact hLp' a ha⟩
    rcases hLs' with rfl | ⟨pn, rfl, hpn, hpnF, -⟩
    · refine ⟨hI2a, fun pi hpi b hb => ?_⟩
      rw [(hst b hb).2]
      simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hpi
      rcases hpi with hpi | rfl
      · exact hk1 pi (List.mem_append_left _ hpi) b (hst b hb).1
      · exact proof_i2_ct hct he (hk1 p (List.mem_append_right _ (List.mem_singleton_self _)) b
          (hst b hb).1)
    · have hB' := hB .begin t ot u u' _ _ θ pre gh x r l θ' pre' gh' x' r' l' ctx
        (a₀ :: L₁) p p' pn rfl rfl he hct hpn hpnF
      refine ⟨?_, fun pi hpi b hb => ?_⟩
      · have e : (a₀ :: L₁) ++ [p', pn] = ((a₀ :: L₁) ++ [p']) ++ [pn] := by simp
        rw [e]
        refine List.pairwise_append.mpr ⟨hI2a, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        intro w hw
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hB' _ (Or.inl ⟨proof_i2b_pre_notSd
            (ctx.inv.i1 a (List.mem_append_left _ ha)).fwd.toFwdAtW ctx.inv.sdG w hw,
            hLp a ha p (List.mem_singleton_self _) w hw⟩)
        · exact hB' _ (Or.inr (Or.inl ⟨w, hw, rfl⟩))
      · rw [(hst b hb).2]
        have hbp : NotGiven M sem G F c c' τ Jr t p.1 p.2 (θ⁻¹ b.2) :=
          hk1 p (List.mem_append_right _ (List.mem_singleton_self _)) b (hst b hb).1
        simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hpi
        rcases hpi with hpi | rfl | rfl
        · exact hk1 pi (List.mem_append_left _ hpi) b (hst b hb).1
        · exact proof_i2_ct hct he hbp
        · exact hB' _ (Or.inl ⟨proof_i2b_pre_notSd ctx.fwd.toFwdAtW ctx.inv.sdG b (hst b hb).1, hbp⟩)

theorem proof_i2_mem_drop {α : Type u} {L : List α} {j : ℕ} {p : α} (h : p ∈ L.drop j) :
    ∃ (k : ℕ) (hk : k < L.length), j ≤ k ∧ L[k] = p := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
  rw [List.length_drop] at hm
  exact ⟨j + m, by omega, by omega, by simp⟩

theorem proof_i2_rtg_map {α β : Type u} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.tail (h _ _ h')

theorem proof_i2_split {α : Type u} (L : List α) (j : ℕ) (hj : j < L.length) :
    L = L.take j ++ L[j] :: L.drop (j + 1) := by
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem proof_i2_fixN {t : 𝔸} {e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)}
    {O : OLRd M sem E G F c τ Jr} {n : 𝔸} (hO : OLOk M sem own G F c τ Jr t e O)
    (hN : NotGiven M sem G F c c' τ Jr t e O n) : O.θ n = n := by
  obtain ⟨_, _, _, _, _, _, hD, _⟩ := hN
  exact hO.fixD n hD

theorem proof_i2_alpha_round (hA : I2AlphaOk sem M own G c τ) {O O' : OLRd M sem E G F c τ Jr}
    (h : OLMvR own O O') {b : 𝔸 × 𝔸} (hb' : b ∈ O'.pre) (hb : b ∈ O.pre) :
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), O.r.2.1.lk.val ℓ = some en →
      O'.r.2.1.lk.val ℓ ≠ some en → O.θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ ℓ' ∈ O.x.pool.lk.dom, (∀ e, O.x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
        O.θ⁻¹ (bdPerm O.pre ℓ') = ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), O.r.2.1.th.val a = some en →
      O'.r.2.1.th.val a ≠ some en → O.θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        O.x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ O.θ⁻¹ (bdPerm O.pre a₀) = a := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, hmE, hMv, -, -, hK, hmv, hz, hch,
    -⟩ := h.mv
  have hf : OLRd.Fwd own O := h.fwd
  have hf' : OLRd.Fwd own O' := h.fwd'
  have hag := h.θ
  unfold OLRd.Fwd at hf hf'
  refine hA _ _ _ O.θ O.pre O.gh O.x O'.θ O'.pre O'.gh O'.x O.r O'.r O.l s.1 O'.l B N lb acc hf hf'
    ?_ ?_ ?_ hmv.1 ?_ ?_ hag b hb' hb <;> (try rw [hr]) <;> rw [hr'] <;> first
      | exact hmE | exact hMv | exact hK | exact hz
      | exact proof_i2_rtg_map Prod.fst (fun a b hab => ⟨hab.1.1, hab.2⟩) hch

theorem proof_i2_alpha_stage (hA : I2AlphaOk sem M own G c τ) {s : 𝔸} {n₀ : ℕ} {t : 𝔸}
    {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ (.thr s n₀) t ot u u' Ls Ls' θ pre gh x r
      l θ' pre' gh' x' r' l') (hn₀ : 0 < n₀) {b : 𝔸 × 𝔸} (hb' : b ∈ pre') (hb : b ∈ pre) :
    (∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), r.2.1.lk.val ℓ = some en →
      r'.2.1.lk.val ℓ ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ ℓ' ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
        θ⁻¹ (bdPerm pre ℓ') = ℓ) ∧
    ∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), r.2.1.th.val a = some en →
      r'.2.1.th.val a ≠ some en → θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) en.2.part →
      ∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
        x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ θ⁻¹ (bdPerm pre a₀) = a := by
  rcases ctx.st with ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s', hr, hr', -, hmE, hMv, -, -, hK, hm, hz, hch,
        hag, -⟩
  · exact absurd h (by simp)
  · rcases h with h | ⟨s'', h⟩
    · exact absurd h (by simp)
    · simp only [S4K.thr.injEq] at h
      omega
  · subst hr hr'
    exact hA E Rs F θ pre gh x θ' pre' gh' x' _ _ l s' l' B N lb acc ctx.fwd ctx.fwd' hmE hMv
      hK.2 hm hz hch hag b hb' hb

theorem proof_i2DarkOk (hSt : I3StDarkOk M sem E own G F c τ Jr)
    (hMv : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ) (hA : I2AlphaOk sem M own G c τ) :
    I2DarkOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro s n₀ t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx h0 h0' n hn
  obtain ⟨-, -, hlen, -, hall⟩ := ctx.el
  have hFr := ctx.inv.toS4Fr
  have hT : ∀ p ∈ Ls, p.2.r.2.1.toTbl = r.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r hFr
  have hT' : ∀ p ∈ Ls', p.2.r.2.1.toTbl = r'.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u' Ls' r' ctx.fr'
  have hmvk : ∀ (k : ℕ) (hk : k < Ls.length) (hk' : k < Ls'.length), k ≠ n₀ →
      ∃ K, OLMv own K Ls[k].2 Ls'[k].2 := by
    intro k hk hk' hkn
    rcases lt_trichotomy k n₀ with h | h | h
    · exact ⟨_, (hall k hk hk').2.1 h⟩
    · exact absurd h hkn
    · exact ⟨_, (hall k hk hk').2.2.2 h⟩
  have hpk : ∀ p ∈ Ls, PreKn p.2.θ p.2.pre p.2.r.1 p.2.l.1 := fun p hp => (ctx.inv.i1 p hp).preKn

  obtain ⟨aft, haft, hNall, hown⟩ : ∃ aft : ℕ → Prop, aft n₀ ∧
      (∀ (k : ℕ) (hk : k < Ls.length), aft k →
        NotGiven M sem G F c c' τ Jr t Ls[k].1 Ls[k].2 n) ∧
      ((∀ (ℓ : 𝔸) (en : Fml × LockE (Part 𝔸 W Fml)), r.2.1.lk.val ℓ = some en →
        r'.2.1.lk.val ℓ ≠ some en → n ∈ supp (𝔸 := 𝔸) en.2.part →
        ∃ (k : ℕ) (hk : k < Ls.length), aft k ∧ (SSA.V76b54c82.SC.Pool.OLRd.SideLk Ls[k].2) ℓ) ∧
       (∀ (a : 𝔸) (en : Fml × ThrE (Part 𝔸 W Fml)), r.2.1.th.val a = some en →
        r'.2.1.th.val a ≠ some en → n ∈ supp (𝔸 := 𝔸) en.2.part →
        ∃ (k : ℕ) (hk : k < Ls.length), aft k ∧ (SSA.V76b54c82.SC.Pool.OLRd.SideTh Ls[k].2) a)) := by
    rcases hn with ⟨j, hj, b, hb', rfl⟩ | ⟨hn₀, b, hb', rfl⟩
    · have hjl : j < Ls.length := by omega
      have hjl' : j < Ls'.length := by omega
      have hR := (hall j hjl hjl').2.1 hj
      have hb := (proof_i2_mvR_pre hR (hpk _ (List.getElem_mem _)) b hb').1
      have hI2 := List.pairwise_iff_getElem.mp ctx.inv.i2
      have h6 := ctx.inv.i6 _ _ _ (proof_i2_split Ls j hjl)
      have hα := proof_i2_alpha_round hA hR hb' hb
      refine ⟨fun k => j < k, hj, fun k hk hjk => hI2 j k hjl hk hjk b hb, ?_, ?_⟩
      · intro ℓ en he he' hk
        have hej : Ls[j].2.r.2.1.lk.val ℓ = some en := by
          rw [show Ls[j].2.r.2.1.lk = Ls[j].2.r.2.1.toTbl.lk from rfl,
            hT _ (List.getElem_mem _)]
          exact he
        have hej' : Ls'[j].2.r.2.1.lk.val ℓ ≠ some en := by
          rw [show Ls'[j].2.r.2.1.lk = Ls'[j].2.r.2.1.toTbl.lk from rfl,
            hT' _ (List.getElem_mem _)]
          exact he'
        obtain ⟨ℓ', hd, hfr, heq⟩ := hα.1 ℓ en hej hej' hk
        obtain ⟨p', hp', hs⟩ := h6.1 ℓ' hd hfr
        rw [heq] at hs
        obtain ⟨k, hk, hjk, rfl⟩ := proof_i2_mem_drop hp'
        exact ⟨k, hk, by omega, hs⟩
      · intro a en he he' hk
        have hej : Ls[j].2.r.2.1.th.val a = some en := by
          rw [show Ls[j].2.r.2.1.th = Ls[j].2.r.2.1.toTbl.th from rfl,
            hT _ (List.getElem_mem _)]
          exact he
        have hej' : Ls'[j].2.r.2.1.th.val a ≠ some en := by
          rw [show Ls'[j].2.r.2.1.th = Ls'[j].2.r.2.1.toTbl.th from rfl,
            hT' _ (List.getElem_mem _)]
          exact he'
        obtain ⟨a₀, Q', p₀, hd, heq⟩ := hα.2 a en hej hej' hk
        obtain ⟨p', hp', hs⟩ := h6.2 a₀ Q' p₀ hd
        rw [heq] at hs
        obtain ⟨k, hk, hjk, rfl⟩ := proof_i2_mem_drop hp'
        exact ⟨k, hk, by omega, hs⟩
    · have hb := (proof_i2_stage_pre ctx (by simp) b hb').1
      have h6 := ctx.inv.i6k
      have hα := proof_i2_alpha_stage hA ctx hn₀ hb' hb
      refine ⟨fun k => 0 < k, hn₀, fun k hk hk0 => ?_, ?_, ?_⟩
      · have hm : Ls[k] ∈ Ls.tail := by
          rw [← List.drop_one]
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact List.mem_iff_getElem.mpr ⟨k', by simp; omega, by simp⟩
        exact ctx.inv.i2k _ hm b hb
      · intro ℓ en he he' hk
        obtain ⟨ℓ', hd, hfr, heq⟩ := hα.1 ℓ en he he' hk
        obtain ⟨p', hp', hs⟩ := h6.1 ℓ' hd hfr
        rw [heq] at hs
        rw [← List.drop_one] at hp'
        obtain ⟨k, hk, hjk, rfl⟩ := proof_i2_mem_drop hp'
        exact ⟨k, hk, by omega, hs⟩
      · intro a en he he' hk
        obtain ⟨a₀, Q', p₀, hd, heq⟩ := hα.2 a en he he' hk
        obtain ⟨p', hp', hs⟩ := h6.2 a₀ Q' p₀ hd
        rw [heq] at hs
        rw [← List.drop_one] at hp'
        obtain ⟨k, hk, hjk, rfl⟩ := proof_i2_mem_drop hp'
        exact ⟨k, hk, by omega, hs⟩

  have hO := ctx.inv.i1 _ (List.getElem_mem h0)
  have hθ : Ls[n₀].2.θ n = n := proof_i2_fixN hO (hNall n₀ h0 haft)
  have hθ' : Ls[n₀].2.θ⁻¹ n = n := by
    have := FinPerm.inv_apply_self (Ls[n₀].2.θ) n
    rwa [hθ] at this
  have hlink := (hall n₀ h0 h0').2.2.1 rfl

  have hβ : ∀ (k : ℕ) (hk : k < Ls.length), aft k → k ≠ n₀ →
      ∃ (hk' : k < Ls'.length) (K : _), OLMv own K Ls[k].2 Ls'[k].2 ∧
        NotGiven M sem G F c c' τ Jr t Ls[k].1 Ls[k].2 (Ls[k].2.θ n) := by
    intro k hk hak hkn
    have hk' : k < Ls'.length := by omega
    obtain ⟨K, hK⟩ := hmvk k hk hk' hkn
    have hN := hNall k hk hak
    refine ⟨hk', K, hK, ?_⟩
    rw [proof_i2_fixN (ctx.inv.i1 _ (List.getElem_mem hk)) hN]
    exact hN
  apply hSt t s _ _ _ hlink hO n
  · intro ℓ en he he' hk
    rw [hθ'] at hk
    by_contra hns
    have hr0 : r.2.1.lk.val ℓ = some en := by
      rw [← hT _ (List.getElem_mem h0)]
      exact he
    have hr0' : r'.2.1.lk.val ℓ ≠ some en := by
      rw [← hT' _ (List.getElem_mem h0')]
      exact he'
    obtain ⟨k, hkl, hak, hside⟩ := hown.1 ℓ en hr0 hr0' hk
    by_cases hkn : k = n₀
    · subst hkn
      exact hns hside
    · obtain ⟨hk', K, hK, hN⟩ := hβ k hkl hak hkn
      refine (hMv ctx.hyp t ot u Ls r hFr _ (List.getElem_mem hkl) K _ hK n hN).1 ℓ en ?_ ?_
        hk hside
      · rw [show Ls[k].2.r.2.1.lk = Ls[k].2.r.2.1.toTbl.lk from rfl, hT _ (List.getElem_mem hkl)]
        exact hr0
      · rw [show Ls'[k].2.r.2.1.lk = Ls'[k].2.r.2.1.toTbl.lk from rfl,
          hT' _ (List.getElem_mem hk')]
        exact hr0'
  · intro a en he he' hk
    rw [hθ'] at hk
    by_contra hns
    have hr0 : r.2.1.th.val a = some en := by
      rw [← hT _ (List.getElem_mem h0)]
      exact he
    have hr0' : r'.2.1.th.val a ≠ some en := by
      rw [← hT' _ (List.getElem_mem h0')]
      exact he'
    obtain ⟨k, hkl, hak, hside⟩ := hown.2 a en hr0 hr0' hk
    by_cases hkn : k = n₀
    · subst hkn
      exact hns hside
    · obtain ⟨hk', K, hK, hN⟩ := hβ k hkl hak hkn
      refine (hMv ctx.hyp t ot u Ls r hFr _ (List.getElem_mem hkl) K _ hK n hN).2 a en ?_ ?_
        hk hside
      · rw [show Ls[k].2.r.2.1.th = Ls[k].2.r.2.1.toTbl.th from rfl, hT _ (List.getElem_mem hkl)]
        exact hr0
      · rw [show Ls'[k].2.r.2.1.th = Ls'[k].2.r.2.1.toTbl.th from rfl,
          hT' _ (List.getElem_mem hk')]
        exact hr0'

theorem proof_s4DkI2Ok (hSt : I3StDarkOk M sem E own G F c τ Jr)
    (hMv : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ) (hA : I2AlphaOk sem M own G c τ)
    (hB : I2BeginOk sem M E own G Rs F Jr J J' sd c c' τ) :
    S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkI2Ok_of (proof_i2DarkOk hSt hMv hA) hB

end

end SSA.V7f394f5c.SC.Pool
