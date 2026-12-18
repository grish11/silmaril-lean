module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI2.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Side.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI2Alpha
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_i2a_isHeld_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld := by
  obtain ⟨R, le⟩ := e
  cases le <;> rfl

theorem proof_i2a_lk {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {en : Fml × LockE (Part 𝔸 W Fml)} (he : r.2.1.lk.val ℓ = some en)
    (hfr : en.2.isHeld = false) :
    (∃ ℓ' ∈ x.pool.lk.dom, (∀ e, x.pool.lk.val ℓ' = some e → e.2.isHeld = false) ∧
      θ⁻¹ (bdPerm pre ℓ') = ℓ) ∨ l.2.1.lk.val (θ ℓ) = some (θ • en) := by
  have h1 := hat.tbl.lk (θ ℓ)
  have h1' : (θ • r.2.1).lk.val (θ ℓ) = _ := h1
  have key : (θ • r.2.1).lk.val (θ ℓ) = some (θ • en) := FMap.smul_val_of_some _ he
  rw [key] at h1'
  set ρ := bdPerm pre
  have hρ : ρ (ρ⁻¹ (θ ℓ)) = θ ℓ := FinPerm.apply_inv_self _ _
  rcases hx : (ρ • x.pool).lk.val (θ ℓ) with _ | e
  · rw [hx] at h1'
    dsimp only at h1'
    split_ifs at h1' with hc
    exact Or.inr h1'.symm
  · rw [hx] at h1'
    dsimp only at h1'
    split_ifs at h1' with hc
    · left
      have hx' : (ρ • x.pool.lk).val (ρ (ρ⁻¹ (θ ℓ))) = some e := by rw [hρ]; exact hx
      rw [FMap.smul_val_apply] at hx'
      rcases hv : x.pool.lk.val (ρ⁻¹ (θ ℓ)) with _ | e'
      · rw [hv] at hx'
        cases hx'
      · rw [hv] at hx'
        have hee : ρ • e' = θ • en :=
          (Option.some.inj hx').trans (Option.some.inj h1').symm
        refine ⟨ρ⁻¹ (θ ℓ), FMap.mem_dom_of_eq_some hv, fun e'' he'' => ?_,
          by rw [hρ, FinPerm.inv_apply_self]⟩
        rw [hv] at he''
        cases he''
        rw [← proof_i2a_isHeld_smul ρ, hee, proof_i2a_isHeld_smul]
        exact hfr
    · exact Or.inr h1'.symm

theorem proof_i2a_th {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {a : 𝔸} {Q : Fml}
    {p : Part 𝔸 W Fml} (he : r.2.1.th.val a = some (Q, .stopped p)) :
    (∃ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml),
      x.pool.th.val a₀ = some (Q', ThrE.stopped p₀) ∧ θ⁻¹ (bdPerm pre a₀) = a) ∨
      l.2.1.th.val (θ a) = some (θ • ((Q, .stopped p) : Fml × ThrE (Part 𝔸 W Fml))) := by
  have h1 := hat.tbl.th (θ a)
  have h1' : (θ • r.2.1).th.val (θ a) = _ := h1
  have key : (θ • r.2.1).th.val (θ a) =
      some (θ • ((Q, .stopped p) : Fml × ThrE (Part 𝔸 W Fml))) := FMap.smul_val_of_some _ he
  rw [key] at h1'
  set ρ := bdPerm pre
  have hρ : ρ (ρ⁻¹ (θ a)) = θ a := FinPerm.apply_inv_self _ _
  split_ifs at h1' with hc1 hc2 hc3
  · left
    have hx' : (ρ • x.pool.th).val (ρ (ρ⁻¹ (θ a))) =
        some (θ • ((Q, .stopped p) : Fml × ThrE (Part 𝔸 W Fml))) := by
      rw [hρ]; exact h1'.symm
    rw [FMap.smul_val_apply] at hx'
    rcases hv : x.pool.th.val (ρ⁻¹ (θ a)) with _ | ⟨Q', te⟩
    · rw [hv] at hx'
      cases hx'
    · rw [hv] at hx'
      have h2 : ρ • te = θ • (ThrE.stopped p : ThrE (Part 𝔸 W Fml)) :=
        congrArg Prod.snd (Option.some.inj hx')
      cases te with
      | running => cases h2
      | stopped p₀ => exact ⟨ρ⁻¹ (θ a), Q', p₀, hv, by rw [hρ, FinPerm.inv_apply_self]⟩
  · exact Or.inr h1'.symm

theorem proof_i2a_step_lk {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : LzStepTo M sem E₀ G Rs F T V sn a b) {m : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.lk.val m = some (R, .free p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.lk.val m = a.2.1.lk.val m := by
  by_contra hne
  obtain ⟨⟨lz, hM, hs, -⟩, -, -⟩ := h
  apply hns
  apply hs
  rcases i3s_move_lk hM he hne with rfl | rfl <;>
    simp only [MvLbl.names, Lbl.names, Finset.mem_union] <;> exact Or.inr hn

theorem proof_i2a_step_th {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : LzStepTo M sem E₀ G Rs F T V sn a b) {m : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.th.val m = some (Q, .stopped p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.th.val m = a.2.1.th.val m := by
  by_contra hne
  obtain ⟨⟨lz, hM, hs, -⟩, -, -⟩ := h
  rcases i3s_move_th hM he hne with rfl | hemp
  · apply hns
    apply hs
    simp only [MvLbl.names, Lbl.names, Finset.mem_union]
    exact Or.inr hn
  · rw [hemp, supp_emp] at hn
    exact absurd hn (Finset.notMem_empty _)

theorem proof_i2a_chain_lk {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) → Prop}
    (hP : ∀ a b, P a b → LzStepTo M sem E₀ G Rs F T V sn a b)
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : Relation.ReflTransGen P a b) {m : 𝔸} {R : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.lk.val m = some (R, .free p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.lk.val m = a.2.1.lk.val m := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact (proof_i2a_step_lk (hP _ _ hbc) (ih.trans he) hn hns).trans ih

theorem proof_i2a_chain_th {T : Tbl 𝔸 W Fml} {V sn : Finset 𝔸}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) →
      (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q) → Prop}
    (hP : ∀ a b, P a b → LzStepTo M sem E₀ G Rs F T V sn a b)
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (h : Relation.ReflTransGen P a b) {m : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml} {n : 𝔸}
    (he : a.2.1.th.val m = some (Q, .stopped p)) (hn : n ∈ supp (𝔸 := 𝔸) p) (hns : n ∉ sn) :
    b.2.1.th.val m = a.2.1.th.val m := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact (proof_i2a_step_th (hP _ _ hbc) (ih.trans he) hn hns).trans ih

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_i2AlphaOk : I2AlphaOk sem M own G c τ := by
  intro E₀ _ Rs₀ F₀ θ pre gh x θ' pre' gh' x' r r' l s l' B N lb acc hf hf' _ _ _ _ h1 hch hag
    b hb' hb
  have hns : b.2 ∉ x'.seen := hf'.proph.seen b hb'
  have hP : ∀ a b, ((sys M sem (Env.lazyOf M sem E₀ G Rs₀ F₀)).move a false b ∧
      LzStepTo M sem E₀ G Rs₀ F₀ (θ' • r'.2.1).toTbl x'.env.free x'.seen a b) →
      LzStepTo M sem E₀ G Rs₀ F₀ (θ' • r'.2.1).toTbl x'.env.free x'.seen a b :=
    fun _ _ h => h.2
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := hf.toFwdAtW.names
  have hag' : ∀ a ∈ sN, θ' a = θ a := fun a ha => hag a (hsub ha) (himg a ha)
  have hσ : θ' • r.2.1 = θ • r.2.1 := Supports.smul_eq_of_eqOn hsupp hag'
  have hRel := i3s_chRel hf'.toFwdAtW
  refine ⟨fun ℓ en he he' hk => ?_, fun a en he he' hk => ?_⟩
  · obtain ⟨R, le⟩ := en
    cases le with
    | held => simp [LockE.part, supp_emp] at hk
    | free r0 =>
      rcases proof_i2a_lk hf.toFwdAtW he rfl with hown | hl0
      · exact hown
      exfalso
      have hℓ : ℓ ∈ sN := (Tbl.supports_lk (Cfg.supports_tbl hsupp) he).1
      have hθℓ := hag' ℓ hℓ
      have hθe : θ' • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml)) =
          θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml)) := by
        have h1 : (θ' • r.2.1).lk.val (θ' ℓ) =
            some (θ' • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        have h2 : (θ • r.2.1).lk.val (θ ℓ) =
            some (θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        rw [hσ, hθℓ, h2] at h1
        exact (Option.some.inj h1).symm
      have hl0' : l.2.1.lk.val (θ ℓ) = some (θ • R, .free (θ • r0)) := hl0
      have hn : b.2 ∈ supp (𝔸 := 𝔸) (θ • r0) := by
        change θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) r0 at hk
        have := mem_supp_smul_of θ hk
        simpa using this
      have hs := proof_i2a_step_lk h1 hl0' hn hns
      have hl' := proof_i2a_chain_lk hP hch (hs.trans hl0') hn hns
      have hf2 : l'.2.1.toTbl.lk.val (θ ℓ) =
          some (θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) := by
        show l'.2.1.lk.val (θ ℓ) = _
        rw [hl', hs, hl0']
        rfl
      have h3 := hRel.1 _ _ hf2 (by rfl)
      rw [← hθℓ, FinPerm.inv_apply_self, ← hθe, inv_smul_smul] at h3
      exact he' h3
  · obtain ⟨Q, te⟩ := en
    cases te with
    | running => simp [ThrE.part, supp_emp] at hk
    | stopped p0 =>
      rcases proof_i2a_th hf.toFwdAtW he with hown | hl0
      · exact hown
      exfalso
      have ha : a ∈ sN := (Tbl.supports_th (Cfg.supports_tbl hsupp) he).1
      have hθa := hag' a ha
      have hθe : θ' • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) =
          θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) := by
        have h1 : (θ' • r.2.1).th.val (θ' a) =
            some (θ' • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        have h2 : (θ • r.2.1).th.val (θ a) =
            some (θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        rw [hσ, hθa, h2] at h1
        exact (Option.some.inj h1).symm
      have hl0' : l.2.1.th.val (θ a) = some (θ • Q, .stopped (θ • p0)) := hl0
      have hn : b.2 ∈ supp (𝔸 := 𝔸) (θ • p0) := by
        change θ⁻¹ b.2 ∈ supp (𝔸 := 𝔸) p0 at hk
        have := mem_supp_smul_of θ hk
        simpa using this
      have hs := proof_i2a_step_th h1 hl0' hn hns
      have hl' := proof_i2a_chain_th hP hch (hs.trans hl0') hn hns
      have hf2 : l'.2.1.toTbl.th.val (θ a) = some (θ • Q, .stopped (θ • p0)) := by
        show l'.2.1.th.val (θ a) = _
        rw [hl', hs, hl0']
      have h3 := hRel.2 _ _ _ hf2
      have h4 : ((θ • Q, .stopped (θ • p0)) : Fml × ThrE (Part 𝔸 W Fml)) =
          θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) := rfl
      rw [h4, ← hθa, FinPerm.inv_apply_self, ← hθe, inv_smul_smul] at h3
      exact he' h3

end

end SSA.V7f394f5c.SC.Pool
