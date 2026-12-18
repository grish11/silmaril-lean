module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI6.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KTbl.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI6
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OwnSided RdL S4I6 S4K)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {β : Type u} [MulAction (FinPerm 𝔸) β]

theorem proof_i6_fmap_real_of_ren {s : Finset 𝔸} {f f' : FMap 𝔸 β} {θ θ' : FinPerm 𝔸}
    (hs : Supports (↑s : Set 𝔸) f) (hag : ∀ a ∈ s, θ' a = θ a) {m : 𝔸}
    (h : (θ • f).val m = (θ' • f').val m) (hne : (θ • f).val m ≠ none) :
    θ'⁻¹ m = θ⁻¹ m ∧ f.val (θ⁻¹ m) = f'.val (θ⁻¹ m) := by
  rw [FMap.smul_val] at hne
  obtain ⟨b, hb⟩ : ∃ b, f.val (θ⁻¹ m) = some b := by
    cases h0 : f.val (θ⁻¹ m) with
    | none => rw [h0] at hne; exact absurd rfl hne
    | some b => exact ⟨b, rfl⟩
  have hk : θ⁻¹ m ∈ s := FMap.dom_subset_of_supports hs (FMap.mem_dom_of_eq_some hb)
  have hθk : θ' (θ⁻¹ m) = m := by rw [hag _ hk]; exact FinPerm.apply_inv_self θ m
  have hinv : θ'⁻¹ m = θ⁻¹ m := by
    conv_lhs => rw [← hθk]
    exact FinPerm.inv_apply_self θ' _
  refine ⟨hinv, ?_⟩
  have hbs : Supports (↑s : Set 𝔸) b := FMap.supports_val hs hb
  have hbe : θ' • b = θ • b := hbs.smul_eq_of_eqOn fun a ha => hag a ha
  rw [FMap.smul_val, FMap.smul_val, hinv, hb] at h
  cases hb' : f'.val (θ⁻¹ m) with
  | none => rw [hb'] at h; cases h
  | some b' =>
    rw [hb'] at h
    have h2 : θ' • b' = θ' • b := by
      rw [hbe]; exact (Option.some.inj h).symm
    rw [smul_left_cancel_iff] at h2
    rw [h2, hb]

theorem proof_i6_fmap_ren_of_real {s : Finset 𝔸} {f f' : FMap 𝔸 β} {θ θ' : FinPerm 𝔸}
    (hs : Supports (↑s : Set 𝔸) f) (hag : ∀ a ∈ s, θ' a = θ a) {n : 𝔸} {b : β}
    (h : f.val n = f'.val n) (hb : f.val n = some b) :
    θ' n = θ n ∧ (θ • f).val (θ n) = (θ' • f').val (θ n) := by
  have hk : n ∈ s := FMap.dom_subset_of_supports hs (FMap.mem_dom_of_eq_some hb)
  have hbs : Supports (↑s : Set 𝔸) b := FMap.supports_val hs hb
  have hbe : θ' • b = θ • b := hbs.smul_eq_of_eqOn fun a ha => hag a ha
  have hθ := hag n hk
  refine ⟨hθ, ?_⟩
  rw [FMap.smul_val_of_some θ hb, ← hθ, FMap.smul_val_of_some θ' (h ▸ hb), hbe]

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
  {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_i6_agree (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) :
    ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) r.2.1.lk ∧ Supports (↑s : Set 𝔸) r.2.1.th ∧
      ∀ a ∈ s, θ' a = θ a := by
  obtain ⟨s, hsub, hsupp, -, himg⟩ := hat.names
  have ht := Tbl.supports_iff.1 (Cfg.supports_tbl hsupp)
  exact ⟨s, ht.1, ht.2, fun a ha => hθ a (hsub ha) (himg a ha)⟩

theorem proof_i6_own_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × LockE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hf : v.2.isHeld = false) :
    ∃ (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val m = some (R, .free p) := by
  have h1 : (bdPerm pre • x.pool.lk).val m = some v := hv
  rw [FMap.smul_val] at h1
  obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.1 h1
  have hfix := kst_own_lk_fix hat hw
  have hk : (bdPerm pre)⁻¹ m = m := by
    conv_rhs => rw [← FinPerm.apply_inv_self (bdPerm pre) m]
    exact hfix.symm
  rw [hk] at hw
  obtain ⟨R, le⟩ := w
  cases le with
  | free p => exact ⟨R, p, hw⟩
  | held =>
    subst hwv
    exact absurd hf (by simp [LockE.isHeld])

theorem proof_i6_own_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × ThrE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).th.val m = some v) :
    m ∈ x.priv ∧ x.pool.th.val m = some ((bdPerm pre)⁻¹ • v) := by
  have h1 : (bdPerm pre • x.pool.th).val m = some v := hv
  rw [FMap.smul_val] at h1
  obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.1 h1
  have hpv : (bdPerm pre)⁻¹ m ∈ x.priv := hat.thPriv (FMap.mem_dom_of_eq_some hw)
  have hfix := mh_priv_fix hat hpv
  have hk : (bdPerm pre)⁻¹ m = m := by
    conv_rhs => rw [← FinPerm.apply_inv_self (bdPerm pre) m]
    exact hfix.symm
  rw [hk] at hw hpv
  refine ⟨hpv, ?_⟩
  rw [hw, ← hwv, inv_smul_smul]

theorem proof_i6_read_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × LockE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hf : v.2.isHeld = false) : (θ • r.2.1).lk.val m = some v := by
  have h1 := hat.tbl.lk m
  change (θ • r.2.1).lk.val m = _ at h1
  rw [h1, hv]
  simp [hf]

theorem proof_i6_read_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {m : 𝔸}
    {v : Fml × ThrE (Part 𝔸 W Fml)} (hv : (bdPerm pre • x.pool).th.val m = some v) :
    (θ • r.2.1).th.val m = some v := by
  have h1 := hat.tbl.th m
  change (θ • r.2.1).th.val m = _ at h1
  have hd : m ∈ (bdPerm pre • x.pool).th.dom := FMap.mem_dom_of_eq_some hv
  have hpv := (proof_i6_own_th hat hv).1
  rw [h1]
  simp only [hd, hpv, true_or, ite_true]
  exact hv

theorem proof_i6_keep_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × LockE (Part 𝔸 W Fml)}
    (hv : (bdPerm pre • x.pool).lk.val m = some v)
    (hv' : (bdPerm pre' • x'.pool).lk.val m = some v) (hf : v.2.isHeld = false) :
    θ'⁻¹ m = θ⁻¹ m ∧ r.2.1.lk.val (θ⁻¹ m) = r'.2.1.lk.val (θ⁻¹ m) ∧
      r.2.1.lk.val (θ⁻¹ m) ≠ none := by
  obtain ⟨s, hs, -, hag⟩ := proof_i6_agree hat hθ
  have h1 : (θ • r.2.1.lk).val m = some v := proof_i6_read_lk hat hv hf
  have h2 : (θ' • r'.2.1.lk).val m = some v := proof_i6_read_lk hat' hv' hf
  obtain ⟨hi, he⟩ := proof_i6_fmap_real_of_ren (f := r.2.1.lk) (f' := r'.2.1.lk) hs hag
    (h1.trans h2.symm) (by rw [h1]; simp)
  refine ⟨hi, he, fun h0 => ?_⟩
  rw [FMap.smul_val, h0] at h1
  cases h1

theorem proof_i6_keep_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × ThrE (Part 𝔸 W Fml)}
    (hv : (bdPerm pre • x.pool).th.val m = some v)
    (hv' : (bdPerm pre' • x'.pool).th.val m = some v) :
    θ'⁻¹ m = θ⁻¹ m ∧ r.2.1.th.val (θ⁻¹ m) = r'.2.1.th.val (θ⁻¹ m) ∧
      r.2.1.th.val (θ⁻¹ m) ≠ none := by
  obtain ⟨s, -, hs, hag⟩ := proof_i6_agree hat hθ
  have h1 : (θ • r.2.1.th).val m = some v := proof_i6_read_th hat hv
  have h2 : (θ' • r'.2.1.th).val m = some v := proof_i6_read_th hat' hv'
  obtain ⟨hi, he⟩ := proof_i6_fmap_real_of_ren (f := r.2.1.th) (f' := r'.2.1.th) hs hag
    (h1.trans h2.symm) (by rw [h1]; simp)
  refine ⟨hi, he, fun h0 => ?_⟩
  rw [FMap.smul_val, h0] at h1
  cases h1

theorem proof_i6_dich_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × LockE (Part 𝔸 W Fml)}
    (hland : l'.2.1.lk.val m = l.2.1.lk.val m ∨ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m)
    (hv' : (bdPerm pre' • x'.pool).lk.val m = some v) (hf : v.2.isHeld = false) :
    (bdPerm pre • x.pool).lk.val m = some v ∨
      r.2.1.lk.val (θ'⁻¹ m) ≠ r'.2.1.lk.val (θ'⁻¹ m) := by
  by_cases hreal : r.2.1.lk.val (θ'⁻¹ m) = r'.2.1.lk.val (θ'⁻¹ m)
  swap
  · exact Or.inr hreal
  left
  obtain ⟨s, hs, -, hag⟩ := proof_i6_agree hat hθ
  have h2 : (θ' • r'.2.1.lk).val m = some v := proof_i6_read_lk hat' hv' hf
  obtain ⟨b, hb⟩ : ∃ b, r'.2.1.lk.val (θ'⁻¹ m) = some b := by
    rw [FMap.smul_val] at h2
    cases h0 : r'.2.1.lk.val (θ'⁻¹ m) with
    | none => rw [h0] at h2; cases h2
    | some b => exact ⟨b, rfl⟩
  obtain ⟨hθn, hren⟩ := proof_i6_fmap_ren_of_real hs hag hreal (hreal.trans hb)
  have hm : θ (θ'⁻¹ m) = m := by rw [← hθn]; exact FinPerm.apply_inv_self θ' m
  rw [hm, h2] at hren
  have hb1 := hat.tbl.lk m
  change (θ • r.2.1).lk.val m = _ at hb1
  have hlv : l.2.1.lk.val m = some v → False := by
    intro hl
    have hlv' : l'.2.1.lk.val m = some v := hland.elim (fun h => h.trans hl) (fun h => h.trans h2)
    obtain ⟨R, p, hx'⟩ := proof_i6_own_lk hat' hv' hf
    by_cases hpv : m ∈ x'.priv
    · have hnd : m ∉ l'.2.1.lk.dom := fun hd => fwdW_priv_lk hat' hd hpv
      rw [FMap.val_eq_none hnd] at hlv'
      cases hlv'
    · rw [kst_cp_lk hat' hx' hpv] at hlv'
      have h3 : v.2.isHeld = true := by rw [← Option.some.inj hlv']; rfl
      rw [hf] at h3
      cases h3
  change (θ • r.2.1).lk.val m = some v at hren
  cases hc : (bdPerm pre • x.pool).lk.val m with
  | some e₀ =>
    rw [hc] at hb1
    by_cases hq : m ∈ x.priv ∨ e₀.2.isHeld = false
    · simp only [hq, ite_true] at hb1
      rw [← hb1, hren]
    · simp only [hq, ite_false] at hb1
      exact (hlv (hb1 ▸ hren)).elim
  | none =>
    rw [hc] at hb1
    by_cases hp : m ∈ (∅ : Finset 𝔸) ∨ m ∈ x.park.2.2.1.dom
    · simp only [hp, ite_true] at hb1
      rw [hb1] at hren
      cases hren
    · simp only [hp, ite_false] at hb1
      exact (hlv (hb1 ▸ hren)).elim

theorem proof_i6_dich_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {m : 𝔸} {v : Fml × ThrE (Part 𝔸 W Fml)}
    (hland : l'.2.1.th.val m = l.2.1.th.val m ∨ l'.2.1.th.val m = (θ' • r'.2.1).th.val m)
    (hv' : (bdPerm pre' • x'.pool).th.val m = some v) :
    (bdPerm pre • x.pool).th.val m = some v ∨
      r.2.1.th.val (θ'⁻¹ m) ≠ r'.2.1.th.val (θ'⁻¹ m) := by
  by_cases hreal : r.2.1.th.val (θ'⁻¹ m) = r'.2.1.th.val (θ'⁻¹ m)
  swap
  · exact Or.inr hreal
  left
  obtain ⟨s, -, hs, hag⟩ := proof_i6_agree hat hθ
  have h2 : (θ' • r'.2.1.th).val m = some v := proof_i6_read_th hat' hv'
  obtain ⟨b, hb⟩ : ∃ b, r'.2.1.th.val (θ'⁻¹ m) = some b := by
    rw [FMap.smul_val] at h2
    cases h0 : r'.2.1.th.val (θ'⁻¹ m) with
    | none => rw [h0] at h2; cases h2
    | some b => exact ⟨b, rfl⟩
  obtain ⟨hθn, hren⟩ := proof_i6_fmap_ren_of_real hs hag hreal (hreal.trans hb)
  have hm : θ (θ'⁻¹ m) = m := by rw [← hθn]; exact FinPerm.apply_inv_self θ' m
  rw [hm, h2] at hren
  change (θ • r.2.1).th.val m = some v at hren
  have hb1 := hat.tbl.th m
  change (θ • r.2.1).th.val m = _ at hb1
  have hlv : l.2.1.th.val m = some v → False := by
    intro hl
    have hlv' : l'.2.1.th.val m = some v := hland.elim (fun h => h.trans hl) (fun h => h.trans h2)
    have hpv := (proof_i6_own_th hat' hv').1
    have hnd : m ∉ l'.2.1.th.dom := fun hd => fwdW_priv_th hat' hd hpv
    rw [FMap.val_eq_none hnd] at hlv'
    cases hlv'
  by_cases hd : m ∈ (bdPerm pre • x.pool).th.dom
  · obtain ⟨w, hw⟩ := FMap.mem_dom_iff.1 hd
    have hpv := (proof_i6_own_th hat hw).1
    simp only [hd, hpv, true_or, ite_true] at hb1
    rw [← hb1, hren]
  · simp only [hd, ite_false] at hb1
    by_cases hp : m ∈ (∅ : Finset 𝔸) ∨ m ∈ x.park.2.1.dom
    · simp only [hp, ite_true] at hb1
      rw [hb1] at hren
      cases hren
    · simp only [hp, ite_false] at hb1
      exact (hlv (hb1 ▸ hren)).elim

theorem proof_i6_new_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {n : 𝔸}
    (hne : r.2.1.lk.val n ≠ r'.2.1.lk.val n) (hsome : r'.2.1.lk.val n ≠ none) :
    l'.2.1.lk.val (θ' n) ≠ l.2.1.lk.val (θ' n) ∧
      l'.2.1.lk.val (θ' n) = (θ' • r'.2.1).lk.val (θ' n) := by
  obtain ⟨s, hs, -, hag⟩ := proof_i6_agree hat hθ
  have hafter : (θ' • r'.2.1.lk).val (θ' n) ≠ none := by
    rw [FMap.smul_val_apply]
    cases h0 : r'.2.1.lk.val n with
    | none => exact absurd h0 hsome
    | some b => simp
  have key : (θ • r.2.1.lk).val (θ' n) = (θ' • r'.2.1.lk).val (θ' n) → False := by
    intro heq
    obtain ⟨hi, he⟩ := proof_i6_fmap_real_of_ren hs hag heq (heq ▸ hafter)
    rw [← hi, FinPerm.inv_apply_self] at he
    exact hne he
  have hb1 := hat.tbl.lk (θ' n)
  have ha1 := hat'.tbl.lk (θ' n)
  change (θ • r.2.1).lk.val (θ' n) = _ at hb1
  change (θ' • r'.2.1).lk.val (θ' n) = _ at ha1
  change (θ • r.2.1).lk.val (θ' n) = (θ' • r'.2.1).lk.val (θ' n) → False at key
  change (θ' • r'.2.1).lk.val (θ' n) ≠ none at hafter
  cases hc : (bdPerm pre • x.pool).lk.val (θ' n) with
  | some e₀ =>
    rw [hc] at hb1 ha1
    by_cases hq : θ' n ∈ x.priv ∨ e₀.2.isHeld = false
    · simp only [hq, ite_true] at hb1 ha1
      exact (key (hb1.trans ha1.symm)).elim
    · simp only [hq, ite_false] at hb1 ha1
      exact ⟨fun heq => key (hb1.trans (heq.symm.trans ha1.symm)), ha1.symm⟩
  | none =>
    rw [hc] at hb1 ha1
    by_cases hp : θ' n ∈ (∅ : Finset 𝔸) ∨ θ' n ∈ x.park.2.2.1.dom
    · simp only [hp, ite_true] at ha1
      exact (hafter ha1).elim
    · simp only [hp, ite_false] at hb1 ha1
      exact ⟨fun heq => key (hb1.trans (heq.symm.trans ha1.symm)), ha1.symm⟩

theorem proof_i6_new_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) {n : 𝔸}
    (hne : r.2.1.th.val n ≠ r'.2.1.th.val n) (hsome : r'.2.1.th.val n ≠ none) :
    l'.2.1.th.val (θ' n) ≠ l.2.1.th.val (θ' n) ∧
      l'.2.1.th.val (θ' n) = (θ' • r'.2.1).th.val (θ' n) := by
  obtain ⟨s, -, hs, hag⟩ := proof_i6_agree hat hθ
  have hafter : (θ' • r'.2.1.th).val (θ' n) ≠ none := by
    rw [FMap.smul_val_apply]
    cases h0 : r'.2.1.th.val n with
    | none => exact absurd h0 hsome
    | some b => simp
  have key : (θ • r.2.1.th).val (θ' n) = (θ' • r'.2.1.th).val (θ' n) → False := by
    intro heq
    obtain ⟨hi, he⟩ := proof_i6_fmap_real_of_ren hs hag heq (heq ▸ hafter)
    rw [← hi, FinPerm.inv_apply_self] at he
    exact hne he
  have hb1 := hat.tbl.th (θ' n)
  have ha1 := hat'.tbl.th (θ' n)
  change (θ • r.2.1).th.val (θ' n) = _ at hb1
  change (θ' • r'.2.1).th.val (θ' n) = _ at ha1
  change (θ • r.2.1).th.val (θ' n) = (θ' • r'.2.1).th.val (θ' n) → False at key
  change (θ' • r'.2.1).th.val (θ' n) ≠ none at hafter
  by_cases hd : θ' n ∈ (bdPerm pre • x.pool).th.dom
  · obtain ⟨w, hw⟩ := FMap.mem_dom_iff.1 hd
    have hpv := (proof_i6_own_th hat hw).1
    simp only [hd, hpv, true_or, ite_true] at hb1 ha1
    exact (key (hb1.trans ha1.symm)).elim
  · simp only [hd, ite_false] at hb1 ha1
    by_cases hp : θ' n ∈ (∅ : Finset 𝔸) ∨ θ' n ∈ x.park.2.1.dom
    · simp only [hp, ite_true] at ha1
      exact (hafter ha1).elim
    · simp only [hp, ite_false] at hb1 ha1
      exact ⟨fun heq => key (hb1.trans (heq.symm.trans ha1.symm)), ha1.symm⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_i6_chain_lands {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {α β : Type u} (g : α → 𝔸 → Option β) (t : 𝔸 → Option β)
    {R : α → α → Prop} (hR : ∀ a b, R a b → ∀ m, g b m ≠ g a m → g b m = t m) {a b : α}
    (h : Relation.ReflTransGen R a b) (m : 𝔸) : g b m = g a m ∨ g b m = t m := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b' c' _ hbc ih =>
    by_cases hc : g c' m = g b' m
    · rcases ih with h | h
      · exact Or.inl (hc.trans h)
      · exact Or.inr (hc.trans h)
    · exact Or.inr (hR _ _ hbc m hc)

theorem proof_i6_held_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml)) :
    (π • e).2.isHeld = e.2.isHeld := by
  obtain ⟨R, le⟩ := e
  cases le <;> rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_i6_transfer {Q : Type u} {T T' : Tbl 𝔸 W Fml} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {x x' : LzSt 𝔸 S W Fml Y Q}
    {L L' : List (RdL M sem E G F c τ Jr)}
    (hos : OwnSided M sem E G F Jr c τ θ pre x L) (htr : i6TrL T T' L L')
    (hb : i6Back T T' θ θ' pre pre' x x' L') :
    OwnSided M sem E G F Jr c τ θ' pre' x' L' := by
  refine ⟨fun ℓ hℓ hfree => ?_, fun a Q' p ha => ?_⟩
  · obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hℓ
    have hv : (bdPerm pre' • x'.pool).lk.val (bdPerm pre' ℓ) = some (bdPerm pre' • e) :=
      FMap.smul_val_of_some (bdPerm pre') he
    have hf : (bdPerm pre' • e).2.isHeld = false := by
      rw [proof_i6_held_smul]; exact hfree e he
    rcases hb.1 _ _ hv hf with ⟨hv0, hθe, hU⟩ | hw
    · have h1 : (bdPerm pre • x.pool.lk).val (bdPerm pre' ℓ) = some (bdPerm pre' • e) := hv0
      rw [FMap.smul_val] at h1
      obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.1 h1
      have hwf : w.2.isHeld = false := by
        rw [← proof_i6_held_smul (bdPerm pre) w, hwv]; exact hf
      obtain ⟨p, hp, hs⟩ := hos.1 _ (FMap.mem_dom_of_eq_some hw) (fun e' he' => by
        rw [hw] at he'; cases he'; exact hwf)
      rw [FinPerm.apply_inv_self] at hs
      obtain ⟨p', hp', hs'⟩ := htr.1 p hp _ hU hs
      exact ⟨p', hp', hθe ▸ hs'⟩
    · exact hw
  · have hv : (bdPerm pre' • x'.pool).th.val (bdPerm pre' a) =
        some (bdPerm pre' • Q', .stopped (bdPerm pre' • p)) :=
      FMap.smul_val_of_some (bdPerm pre') ha
    rcases hb.2 _ _ _ hv with ⟨hv0, hθe, hU⟩ | hw
    · have h1 : (bdPerm pre • x.pool.th).val (bdPerm pre' a) =
          some (bdPerm pre' • Q', .stopped (bdPerm pre' • p)) := hv0
      rw [FMap.smul_val] at h1
      obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.1 h1
      have hw' : x.pool.th.val ((bdPerm pre)⁻¹ (bdPerm pre' a)) =
          some ((bdPerm pre)⁻¹ • bdPerm pre' • Q',
            .stopped ((bdPerm pre)⁻¹ • bdPerm pre' • p)) := by
        rw [hw]
        congr 1
        show w = (bdPerm pre)⁻¹ •
          ((bdPerm pre' • Q', ThrE.stopped (bdPerm pre' • p)) : Fml × ThrE (Part 𝔸 W Fml))
        rw [← hwv, inv_smul_smul]
      obtain ⟨p₁, hp₁, hs⟩ := hos.2 _ _ _ hw'
      rw [FinPerm.apply_inv_self] at hs
      obtain ⟨p', hp', hs'⟩ := htr.2 p₁ hp₁ _ hU hs
      exact ⟨p', hp', hθe ▸ hs'⟩
    · exact hw

theorem proof_i6_start_ownSided {Q : Type u} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {g : Part 𝔸 W Fml} {q : Q} {sn : Finset 𝔸} {L : List (RdL M sem E G F c τ Jr)} :
    OwnSided M sem E G F Jr c τ θ pre (LzSt.start S Y g q sn) L := by
  refine ⟨fun ℓ hℓ _ => ?_, fun a Q' p ha => ?_⟩
  · have h0 : (LzSt.start S Y g q sn).pool.lk.val ℓ = none := rfl
    rw [FMap.mem_dom_iff, h0] at hℓ
    simp at hℓ
  · have h0 : (LzSt.start S Y g q sn).pool.th.val a = none := rfl
    rw [h0] at ha
    cases ha

theorem proof_i6_idx {Ls : List (RdL M sem E G F c τ Jr)} (h : S4I6 M sem E G F Jr c τ Ls) (j : ℕ)
    (hj : j < Ls.length) :
    OwnSided M sem E G F Jr c τ Ls[j].2.θ Ls[j].2.pre Ls[j].2.x (Ls.drop (j + 1)) := by
  refine h (Ls.take j) (Ls.drop (j + 1)) Ls[j] ?_
  rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem proof_i6_of_idx {Ls : List (RdL M sem E G F c τ Jr)}
    (h : ∀ j (hj : j < Ls.length),
      OwnSided M sem E G F Jr c τ Ls[j].2.θ Ls[j].2.pre Ls[j].2.x (Ls.drop (j + 1))) :
    S4I6 M sem E G F Jr c τ Ls := by
  intro L₁ L₂ p hLs
  subst hLs
  have := h L₁.length (by simp)
  simpa using this

theorem proof_i6_trL_drop {T T' : Tbl 𝔸 W Fml} {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    (hlen : Ls.length ≤ Ls'.length)
    (h : ∀ i (hi : i < Ls.length) (hi' : i < Ls'.length), i6Tr1 T T' Ls[i].2 Ls'[i].2)
    (k : ℕ) : i6TrL T T' (Ls.drop k) (Ls'.drop k) := by
  have key : ∀ p ∈ Ls.drop k, ∃ i, ∃ (hi : i < Ls.length) (hi' : i < Ls'.length),
      Ls[i] = p ∧ Ls'[i] ∈ Ls'.drop k := by
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.mem_drop_iff_getElem.1 hp
    refine ⟨k + j, by omega, by omega, hpj, ?_⟩
    exact List.mem_drop_iff_getElem.2 ⟨j, by omega, rfl⟩
  refine ⟨fun p hp n hU hs => ?_, fun p hp a hU hs => ?_⟩
  · obtain ⟨i, hi, hi', rfl, hm⟩ := key p hp
    exact ⟨_, hm, (h i hi hi').1 n hU hs⟩
  · obtain ⟨i, hi, hi', rfl, hm⟩ := key p hp
    exact ⟨_, hm, (h i hi hi').2 a hU hs⟩

theorem proof_i6_tr1_refl {T : Tbl 𝔸 W Fml} {O : OLRd M sem E G F c τ Jr} : i6Tr1 T T O O :=
  ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem proof_i6_tr1_st {T T' : Tbl 𝔸 W Fml} {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr}
    (hs : OLSt own s O O') (hT : O.r.2.1.toTbl = T) : i6Tr1 T T' O O' := by
  have hk := olKeepStOk (sem := sem) (M := M) (E := E) (own := own) (G := G) (F := F) (Jr := Jr)
    (c := c) (τ := τ) s O O' hs
  refine ⟨fun n hU hside => hk.1 n ?_ hside, fun a hU hside => hk.2 a ?_ hside⟩
  · have h1 : O.r.2.1.lk.val n = T.lk.val n := by rw [← hT]
    cases h0 : T.lk.val n with
    | none => exact absurd h0 hU.2
    | some e => exact ⟨e, h1.trans h0⟩
  · have h1 : O.r.2.1.th.val a = T.th.val a := by rw [← hT]
    cases h0 : T.th.val a with
    | none => exact absurd h0 hU.2
    | some e => exact ⟨e, h1.trans h0⟩

theorem proof_i6_tr1_mv (hK : OLKeepMvOk sem M E own G F Jr c τ) {T T' : Tbl 𝔸 W Fml}
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Tr1 T T' O O' := by
  have hk := hK K O O' h
  refine ⟨fun n hU hside => ?_, fun a hU hside => ?_⟩
  · have h1 : O.r.2.1.lk.val n = T.lk.val n := by rw [← hT]
    have h2 : O'.r.2.1.lk.val n = T'.lk.val n := by rw [← hT']
    cases h0 : T.lk.val n with
    | none => exact absurd h0 hU.2
    | some e =>
      exact (hk.1 n e (h1.trans h0) (h2.trans (hU.1.symm.trans h0)) hside).1
  · have h1 : O.r.2.1.th.val a = T.th.val a := by rw [← hT]
    have h2 : O'.r.2.1.th.val a = T'.th.val a := by rw [← hT']
    cases h0 : T.th.val a with
    | none => exact absurd h0 hU.2
    | some e =>
      exact (hk.2 a e (h1.trans h0) (h2.trans (hU.1.symm.trans h0)) hside).1

theorem proof_i6_tr1_ct (hK : OLKeepMvOk sem M E own G F Jr c τ) {T T' : Tbl 𝔸 W Fml} {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Tr1 T T' O O' := by
  obtain ⟨O₁, hst, htb, -, hmc⟩ := h
  have h1 := proof_i6_tr1_st (T' := T) hst hT
  have h2 := proof_i6_tr1_mv hK hmc (htb.trans hT) hT'
  exact ⟨fun n hU hs => h2.1 n hU (h1.1 n ⟨rfl, hU.2⟩ hs),
    fun a hU hs => h2.2 a hU (h1.2 a ⟨rfl, hU.2⟩ hs)⟩

theorem proof_i6_back_keep {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {G₀ : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F₀ : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F₀ d).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G₀ Rs F₀).Q}
    {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    (hat : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) (hT : r.2.1.toTbl = T) (hT' : r'.2.1.toTbl = T')
    (hlk : ∀ m v, (bdPerm pre' • x'.pool).lk.val m = some v →
      (bdPerm pre • x.pool).lk.val m = some v)
    (hth : ∀ m v, (bdPerm pre' • x'.pool).th.val m = some v →
      (bdPerm pre • x.pool).th.val m = some v) :
    i6Back T T' θ θ' pre pre' x x' L' := by
  subst hT hT'
  refine ⟨fun m v hv' hf => Or.inl ?_, fun m Q' p hv' => Or.inl ?_⟩
  · have hv := hlk m v hv'
    obtain ⟨h1, h2, h3⟩ := proof_i6_keep_lk hat hat' hθ hv hv' hf
    exact ⟨hv, h1, h2, h3⟩
  · have hv := hth m _ hv'
    obtain ⟨h1, h2, h3⟩ := proof_i6_keep_th hat hat' hθ hv hv'
    exact ⟨hv, h1, h2, h3⟩

theorem proof_i6_back_dich {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
    {G₀ : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F₀ : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
    {pre pre' : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F₀ d).Q}
    {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G₀ Rs F₀).Q}
    {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    (hat : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E₀ own G₀ Rs F₀ τz d θ' pre' gh' x' r' l')
    (hθ : ∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) (hT : r.2.1.toTbl = T) (hT' : r'.2.1.toTbl = T')
    (hll : ∀ m, l'.2.1.lk.val m = l.2.1.lk.val m ∨ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m)
    (hlt : ∀ m, l'.2.1.th.val m = l.2.1.th.val m ∨ l'.2.1.th.val m = (θ' • r'.2.1).th.val m)
    (hwit : ∀ n, T.lk.val n ≠ T'.lk.val n → T'.lk.val n ≠ none → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) n)
    (hwitT : ∀ n, T.th.val n ≠ T'.th.val n → T'.th.val n ≠ none → ∃ p' ∈ L', (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) n) :
    i6Back T T' θ θ' pre pre' x x' L' := by
  subst hT hT'
  refine ⟨fun m v hv' hf => ?_, fun m Q' p hv' => ?_⟩
  · rcases proof_i6_dich_lk hat hat' hθ (hll m) hv' hf with hv | hch
    · obtain ⟨h1, h2, h3⟩ := proof_i6_keep_lk hat hat' hθ hv hv' hf
      exact Or.inl ⟨hv, h1, h2, h3⟩
    · refine Or.inr (hwit _ hch ?_)
      have h2 : (θ' • r'.2.1.lk).val m = some v := proof_i6_read_lk hat' hv' hf
      rw [FMap.smul_val] at h2
      intro h0
      change r'.2.1.lk.val (θ'⁻¹ m) = none at h0
      rw [h0] at h2
      cases h2
  · rcases proof_i6_dich_th hat hat' hθ (hlt m) hv' with hv | hch
    · obtain ⟨h1, h2, h3⟩ := proof_i6_keep_th hat hat' hθ hv hv'
      exact Or.inl ⟨hv, h1, h2, h3⟩
    · refine Or.inr (hwitT _ hch ?_)
      have h2 : (θ' • r'.2.1.th).val m = some (Q', .stopped p) := proof_i6_read_th hat' hv'
      rw [FMap.smul_val] at h2
      intro h0
      change r'.2.1.th.val (θ'⁻¹ m) = none at h0
      rw [h0] at h2
      cases h2

theorem proof_i6_side_new {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') :
    (∀ n, O.r.2.1.lk.val n ≠ O'.r.2.1.lk.val n → O'.r.2.1.lk.val n ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideLk O') n) ∧
    ∀ n, O.r.2.1.th.val n ≠ O'.r.2.1.th.val n → O'.r.2.1.th.val n ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideTh O') n := by
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  refine ⟨fun n hne hsome => ?_, fun n hne hsome => ?_⟩
  · obtain ⟨h1, h2⟩ := proof_i6_new_lk hat hat' hs.θ hne hsome
    exact ⟨(hs.lz.2.1 (O'.θ n)).2 (Or.inr h1), h2⟩
  · obtain ⟨h1, h2⟩ := proof_i6_new_th hat hat' hs.θ hne hsome
    exact ⟨(hs.lz.2.2 (O'.θ n)).2 (Or.inr h1), h2⟩

theorem proof_i6_olmv_lands
    {K : Cfg 𝔸 S W Fml (Y ⊕ A) → Cfg 𝔸 S W Fml (Y ⊕ A) →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q →
      Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Bool →
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q → Prop}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMv own K O O') :
    (∀ m, O'.l.2.1.lk.val m = O.l.2.1.lk.val m ∨
      O'.l.2.1.lk.val m = (O'.θ • O'.r.2.1).lk.val m) ∧
    ∀ m, O'.l.2.1.th.val m = O.l.2.1.th.val m ∨
      O'.l.2.1.th.val m = (O'.θ • O'.r.2.1).th.val m := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, -, hr', -, -, -, -, -, -, -, hlz, hch, -⟩ :=
    h.mv
  have hσ : O'.r.2.1 = σr' := by rw [hr']
  have hch' := Relation.ReflTransGen.head
    (r := fun a b => LzStepTo M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F) (O'.θ • σr').toTbl O'.x.env.free O'.x.seen a.1 b.1)
    (a := (O.l, O.PL, O.PT)) hlz
    (Relation.ReflTransGen.mono (fun a b hab => hab.2) _ _ hch)
  rw [hσ]
  exact ⟨fun m => proof_i6_chain_lands (fun a m => a.1.2.1.lk.val m)
      (fun m => ((O'.θ • σr').toTbl).lk.val m) (fun a b hab m hm => hab.2.1 m hm) hch' m,
    fun m => proof_i6_chain_lands (fun a m => a.1.2.1.th.val m)
      (fun m => ((O'.θ • σr').toTbl).th.val m) (fun a b hab m hm => hab.2.2 m hm) hch' m⟩

theorem proof_i6_olmvE_own {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') :
    (∀ m v, (bdPerm O'.pre • O'.x.pool).lk.val m = some v →
      (bdPerm O.pre • O.x.pool).lk.val m = some v) ∧
    ∀ m v, (bdPerm O'.pre • O'.x.pool).th.val m = some v →
      (bdPerm O.pre • O.x.pool).th.val m = some v := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, -, -, -, -, -, -, -, hK, -, -, -, hrec⟩ :=
    h.mv
  exact ⟨hrec.ownLk (Or.inl hK.1), hrec.ownTh (Or.inl hK.1)⟩

theorem proof_i6_olmvC_own {t : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (h : OLMvC own t O O') :
    (∀ m v, (bdPerm O'.pre • O'.x.pool).lk.val m = some v →
      (bdPerm O.pre • O.x.pool).lk.val m = some v) ∧
    ∀ m v, (bdPerm O'.pre • O'.x.pool).th.val m = some v →
      (bdPerm O.pre • O.x.pool).th.val m = some v := by
  obtain ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, -, -, -, -, -, -, -, hK, -, -, -, hrec⟩ :=
    h.mv
  exact ⟨hrec.ownLk (Or.inr ⟨t, hK⟩), hrec.ownTh (Or.inr ⟨t, hK⟩)⟩

theorem proof_i6_back_st {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)} {s : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' :=
  proof_i6_back_keep hs.fwd.toFwdAtW hs.fwd'.toFwdAtW hs.θ hT hT'
    (fun m v h => by rw [hs.x, hs.pre] at h; exact h)
    (fun m v h => by rw [hs.x, hs.pre] at h; exact h)

theorem proof_i6_back_mvE {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLMvE own O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' :=
  proof_i6_back_keep h.fwd.toFwdAtW h.fwd'.toFwdAtW h.θ hT hT' (proof_i6_olmvE_own h).1 (proof_i6_olmvE_own h).2

theorem proof_i6_back_ct {T T' : Tbl 𝔸 W Fml} {L' : List (RdL M sem E G F c τ Jr)} {t : 𝔸}
    {O O' : OLRd M sem E G F c τ Jr} (h : OLCt own t O O') (hT : O.r.2.1.toTbl = T)
    (hT' : O'.r.2.1.toTbl = T') : i6Back T T' O.θ O'.θ O.pre O'.pre O.x O'.x L' := by
  obtain ⟨O₁, hst, htb, -, hmc⟩ := h
  have b1 : i6Back (L' := L') T T O.θ O₁.θ O.pre O₁.pre O.x O₁.x := proof_i6_back_st hst hT (htb.trans hT)
  have b2 : i6Back (L' := L') T T' O₁.θ O'.θ O₁.pre O'.pre O₁.x O'.x :=
    proof_i6_back_keep hmc.fwd.toFwdAtW hmc.fwd'.toFwdAtW hmc.θ (htb.trans hT) hT'
      (proof_i6_olmvC_own hmc).1 (proof_i6_olmvC_own hmc).2
  refine ⟨fun m v hv' hf => ?_, fun m Q' p hv' => ?_⟩
  · rcases b2.1 m v hv' hf with ⟨hv1, h1, hU1⟩ | hw
    · rcases b1.1 m v hv1 hf with ⟨hv0, h0, hU0⟩ | hw
      · refine Or.inl ⟨hv0, h1.trans h0, ?_⟩
        rw [h0] at hU1
        exact ⟨hU0.1.trans hU1.1, hU0.2⟩
      · rw [← h1] at hw; exact Or.inr hw
    · exact Or.inr hw
  · rcases b2.2 m Q' p hv' with ⟨hv1, h1, hU1⟩ | hw
    · rcases b1.2 m Q' p hv1 with ⟨hv0, h0, hU0⟩ | hw
      · refine Or.inl ⟨hv0, h1.trans h0, ?_⟩
        rw [h0] at hU1
        exact ⟨hU0.1.trans hU1.1, hU0.2⟩
      · rw [← h1] at hw; exact Or.inr hw
    · exact Or.inr hw

theorem proof_i6_mem_drop {α : Type u} {L : List α} {k i : ℕ} (hk : k ≤ i) (hi : i < L.length) :
    L[i] ∈ L.drop k :=
  List.mem_drop_iff_getElem.2 ⟨i - k, by omega, by congr 1; omega⟩

theorem proof_i6_begin_rounds (hK : OLKeepMvOk sem M E own G F Jr c τ) {t : 𝔸}
    {L₀ Lx : List (RdL M sem E G F c τ Jr)} {p p' : RdL M sem E G F c τ Jr}
    {T T' : Tbl 𝔸 W Fml} (hct : OLCt own t p.2 p'.2)
    (hfw : ∀ q ∈ L₀, OLRd.Fwd own q.2)
    (hT : ∀ q ∈ L₀ ++ [p], q.2.r.2.1.toTbl = T) (hT' : ∀ q ∈ L₀ ++ p' :: Lx, q.2.r.2.1.toTbl = T')
    (hx : ∀ q ∈ Lx, ∃ (g : Part 𝔸 W Fml)
      (q₀ : LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q) (sn : Finset 𝔸),
      q.2.x = LzSt.start S Y g q₀ sn)
    (hI6 : S4I6 M sem E G F Jr c τ (L₀ ++ [p])) :
    S4I6 M sem E G F Jr c τ (L₀ ++ p' :: Lx) ∧
      i6TrL T T' (L₀ ++ [p]).tail (L₀ ++ p' :: Lx).tail := by
  have hlen : (L₀ ++ [p]).length ≤ (L₀ ++ p' :: Lx).length := by simp
  have hper : ∀ i (hi : i < (L₀ ++ [p]).length) (hi' : i < (L₀ ++ p' :: Lx).length),
      i6Tr1 T T' (L₀ ++ [p])[i].2 (L₀ ++ p' :: Lx)[i].2 := by
    intro i hi hi'
    rcases Nat.lt_or_ge i L₀.length with h | h
    · rw [List.getElem_append_left h, List.getElem_append_left h]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · have hi0 : i = L₀.length := by simp at hi; omega
      subst hi0
      have e1 : (L₀ ++ [p])[L₀.length] = p := by simp
      have e2 : (L₀ ++ p' :: Lx)[L₀.length] = p' := by simp
      rw [e1, e2]
      exact proof_i6_tr1_ct hK hct (hT p (by simp)) (hT' p' (by simp))
  have htr := proof_i6_trL_drop hlen hper
  refine ⟨proof_i6_of_idx fun j hj' => ?_, by rw [← List.drop_one, ← List.drop_one]; exact htr 1⟩
  rcases lt_trichotomy j L₀.length with h | h | h
  · have hj : j < (L₀ ++ [p]).length := by simp; omega
    have e' : (L₀ ++ p' :: Lx)[j] = L₀[j] := List.getElem_append_left h
    have e : (L₀ ++ [p])[j] = L₀[j] := List.getElem_append_left h
    have hos := proof_i6_idx hI6 j hj
    rw [e] at hos
    rw [e']
    have hq : L₀[j] ∈ L₀ := List.getElem_mem h
    refine proof_i6_transfer hos (htr (j + 1)) ?_
    exact proof_i6_back_keep (hfw _ hq).toFwdAtW (hfw _ hq).toFwdAtW (fun _ _ _ => rfl)
      (hT _ (by simp [hq])) (by rw [← e']; exact hT' _ (List.getElem_mem hj'))
      (fun _ _ h => h) (fun _ _ h => h)
  · subst h
    have hj : L₀.length < (L₀ ++ [p]).length := by simp
    have e' : (L₀ ++ p' :: Lx)[L₀.length] = p' := by simp
    have e : (L₀ ++ [p])[L₀.length] = p := by simp
    have hos := proof_i6_idx hI6 L₀.length hj
    rw [e] at hos
    rw [e']
    refine proof_i6_transfer hos (htr (L₀.length + 1)) ?_
    exact proof_i6_back_ct hct (hT p (by simp)) (hT' p' (by simp))
  · have hmem : (L₀ ++ p' :: Lx)[j] ∈ Lx := by
      have := proof_i6_mem_drop (k := L₀.length + 1) (by omega) hj'
      simpa using this
    obtain ⟨g, q₀, sn, hxs⟩ := hx _ hmem
    rw [hxs]
    exact proof_i6_start_ownSided

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_i6_stage_back {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (ctx : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ'
      pre' gh' x' r' l')
    (hwit : ∀ (s : 𝔸) (n : ℕ), kd = .thr s n → 0 < n →
      (∀ k, r.2.1.lk.val k ≠ r'.2.1.lk.val k → r'.2.1.lk.val k ≠ none →
        ∃ p' ∈ Ls'.tail, (SSA.V76b54c82.SC.Pool.OLRd.SideLk p'.2) k) ∧
      ∀ k, r.2.1.th.val k ≠ r'.2.1.th.val k → r'.2.1.th.val k ≠ none →
        ∃ p' ∈ Ls'.tail, (SSA.V76b54c82.SC.Pool.OLRd.SideTh p'.2) k) :
    i6Back r.2.1.toTbl r'.2.1.toTbl θ θ' pre pre' x x' Ls'.tail := by
  have hat := ctx.fwd.toFwdAtW
  have hat' := ctx.fwd'.toFwdAtW
  rcases ctx.st with ⟨-, hθ, hpre, hx, hr, -⟩ | ⟨-, -, -, -, hpre, hx, hag⟩ |
      ⟨D, σr, σr', q, q', B, N, lb, z, acc, s, hr, hr', -, -, -, -, -, hmk, -, hlz, hch, hag,
        hrec⟩
  · subst hθ hpre hx hr
    exact proof_i6_back_keep hat hat' (fun _ _ _ => rfl) rfl rfl (fun _ _ h => h) (fun _ _ h => h)
  · subst hpre hx
    exact proof_i6_back_keep hat hat' hag rfl rfl (fun _ _ h => h) (fun _ _ h => h)
  · subst hr hr'
    cases kd with
    | thr s₀ n =>
      obtain ⟨hn, -⟩ := hmk
      have hch' := Relation.ReflTransGen.head
        (r := fun a b => LzStepTo M sem E G Rs F (θ' • σr').toTbl x'.env.free x'.seen a b)
        hlz (Relation.ReflTransGen.mono (fun a b hab => hab.2) _ _ hch)
      have hw := hwit s₀ n rfl hn
      exact proof_i6_back_dich hat hat' hag rfl rfl
        (fun m => proof_i6_chain_lands (fun a m => a.2.1.lk.val m)
          (fun m => ((θ' • σr').toTbl).lk.val m) (fun a b hab m hm => hab.2.1 m hm) hch' m)
        (fun m => proof_i6_chain_lands (fun a m => a.2.1.th.val m)
          (fun m => ((θ' • σr').toTbl).th.val m) (fun a b hab m hm => hab.2.2 m hm) hch' m)
        hw.1 hw.2
    | env =>
      exact proof_i6_back_keep hat hat' hag rfl rfl (hrec.ownLk (Or.inl hmk))
        (hrec.ownTh (Or.inl hmk))
    | cont =>
      exact proof_i6_back_keep hat hat' hag rfl rfl (hrec.ownLk (Or.inr ⟨_, hmk⟩))
        (hrec.ownTh (Or.inr ⟨_, hmk⟩))
    | ret => exact (hmk : False).elim
    | begin => exact (hmk : False).elim

theorem proof_s4DkI6Ok (hK : OLKeepMvOk sem M E own G F Jr c τ) :
    S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' ctx
  have hT : ∀ p ∈ Ls, p.2.r.2.1.toTbl = r.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u Ls r ctx.inv.toS4Fr
  have hT' : ∀ p ∈ Ls', p.2.r.2.1.toTbl = r'.2.1.toTbl :=
    s4TblOk sem M E own G F Jr J sd c τ t ot u' Ls' r' ctx.fr'
  have hI6 := ctx.inv.i6
  have hI6k := ctx.inv.i6k
  have hfw : ∀ q ∈ Ls, OLRd.Fwd own q.2 := fun q hq => (ctx.inv.i1 q hq).fwd

  have hnew : ∀ (s : 𝔸) (n : ℕ) (hn : n < Ls.length) (hn' : n < Ls'.length),
      OLSt own s Ls[n].2 Ls'[n].2 →
      (∀ k, r.2.1.lk.val k ≠ r'.2.1.lk.val k → r'.2.1.lk.val k ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideLk Ls'[n].2) k) ∧
      ∀ k, r.2.1.th.val k ≠ r'.2.1.th.val k → r'.2.1.th.val k ≠ none → (SSA.V76b54c82.SC.Pool.OLRd.SideTh Ls'[n].2) k := by
    intro s n hn hn' hs
    have e := hT _ (List.getElem_mem hn)
    have e' := hT' _ (List.getElem_mem hn')
    have hl : Ls[n].2.r.2.1.lk = r.2.1.lk := congrArg Tbl.lk e
    have hl' : Ls'[n].2.r.2.1.lk = r'.2.1.lk := congrArg Tbl.lk e'
    have ht : Ls[n].2.r.2.1.th = r.2.1.th := congrArg Tbl.th e
    have ht' : Ls'[n].2.r.2.1.th = r'.2.1.th := congrArg Tbl.th e'
    refine ⟨fun k hne hsome => (proof_i6_side_new hs).1 k ?_ ?_,
      fun k hne hsome => (proof_i6_side_new hs).2 k ?_ ?_⟩
    · rw [hl, hl']; exact hne
    · rw [hl']; exact hsome
    · rw [ht, ht']; exact hne
    · rw [ht']; exact hsome
  cases kd with
  | ret =>
    obtain ⟨-, hL⟩ := ctx.el
    subst hL
    refine ⟨hI6, proof_i6_transfer hI6k ⟨fun p hp _ _ h => ⟨p, hp, h⟩, fun p hp _ _ h => ⟨p, hp, h⟩⟩
      (proof_i6_stage_back ctx fun _ _ h => by cases h)⟩
  | thr s n =>
    obtain ⟨hn, -, hlen, -, hper⟩ := ctx.el
    have hn' : n < Ls'.length := hlen ▸ hn
    have hst : OLSt own s Ls[n].2 Ls'[n].2 := (hper n hn hn').2.2.1 rfl
    have htr : ∀ k, i6TrL r.2.1.toTbl r'.2.1.toTbl (Ls.drop k) (Ls'.drop k) := by
      refine proof_i6_trL_drop (le_of_eq hlen.symm) fun i hi hi' => ?_
      obtain ⟨-, h1, h2, h3⟩ := hper i hi hi'
      have e := hT _ (List.getElem_mem hi)
      have e' := hT' _ (List.getElem_mem hi')
      rcases lt_trichotomy i n with h | h | h
      · exact proof_i6_tr1_mv hK (h1 h) e e'
      · exact proof_i6_tr1_st (h2 h) e
      · exact proof_i6_tr1_mv hK (h3 h) e e'
    refine ⟨proof_i6_of_idx fun j hj' => ?_, ?_⟩
    · have hj : j < Ls.length := hlen ▸ hj'
      obtain ⟨-, h1, h2, h3⟩ := hper j hj hj'
      have e := hT _ (List.getElem_mem hj)
      have e' := hT' _ (List.getElem_mem hj')
      refine proof_i6_transfer (proof_i6_idx hI6 j hj) (htr (j + 1)) ?_
      rcases lt_trichotomy j n with h | h | h
      · have hR := h1 h
        have hw := hnew s n hn hn' hst
        exact proof_i6_back_dich hR.fwd.toFwdAtW hR.fwd'.toFwdAtW hR.θ e e'
          (proof_i6_olmv_lands hR).1 (proof_i6_olmv_lands hR).2
          (fun k hne hsome => ⟨_, proof_i6_mem_drop (by omega) hn', hw.1 k hne hsome⟩)
          (fun k hne hsome => ⟨_, proof_i6_mem_drop (by omega) hn', hw.2 k hne hsome⟩)
      · exact proof_i6_back_st (h2 h) e e'
      · exact proof_i6_back_mvE (h3 h) e e'
    · rw [← List.drop_one] at hI6k ⊢
      refine proof_i6_transfer hI6k (htr 1) ?_
      rw [List.drop_one]
      refine proof_i6_stage_back ctx fun s₀ n₀ hk hpos => ?_
      cases hk
      have hw := hnew s n hn hn' hst
      rw [← List.drop_one]
      exact ⟨fun k hne hsome => ⟨_, proof_i6_mem_drop (by omega) hn', hw.1 k hne hsome⟩,
        fun k hne hsome => ⟨_, proof_i6_mem_drop (by omega) hn', hw.2 k hne hsome⟩⟩
  | env =>
    obtain ⟨-, hlen, hper⟩ := ctx.el
    have htr : ∀ k, i6TrL r.2.1.toTbl r'.2.1.toTbl (Ls.drop k) (Ls'.drop k) := by
      refine proof_i6_trL_drop (le_of_eq hlen.symm) fun i hi hi' => ?_
      exact proof_i6_tr1_mv hK (hper i hi hi').2 (hT _ (List.getElem_mem hi))
        (hT' _ (List.getElem_mem hi'))
    refine ⟨proof_i6_of_idx fun j hj' => ?_, ?_⟩
    · have hj : j < Ls.length := hlen ▸ hj'
      exact proof_i6_transfer (proof_i6_idx hI6 j hj) (htr (j + 1))
        (proof_i6_back_mvE (hper j hj hj').2 (hT _ (List.getElem_mem hj))
          (hT' _ (List.getElem_mem hj')))
    · rw [← List.drop_one] at hI6k ⊢
      refine proof_i6_transfer hI6k (htr 1) ?_
      rw [List.drop_one]
      exact proof_i6_stage_back ctx fun _ _ h => by cases h
  | cont =>
    obtain ⟨-, p, p', hLs, -, hct, hLs'⟩ := ctx.el
    subst hLs
    have hext : ∃ Lx : List (RdL M sem E G F c τ Jr), Ls' = [] ++ p' :: Lx ∧
        ∀ q ∈ Lx, ∃ (g : Part 𝔸 W Fml)
          (q₀ : LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q) (sn : Finset 𝔸),
          q.2.x = LzSt.start S Y g q₀ sn := by
      rcases hLs' with h | ⟨pn, h, hpn, -⟩
      · exact ⟨[], h, by simp⟩
      · refine ⟨[pn], h, fun q hq => ?_⟩
        rw [List.mem_singleton] at hq
        subst hq
        exact ⟨_, _, _, hpn.x⟩
    obtain ⟨Lx, hLx, hxs⟩ := hext
    subst hLx
    obtain ⟨h1, -⟩ := proof_i6_begin_rounds hK (L₀ := []) hct (by simp) hT hT' hxs hI6
    refine ⟨h1, proof_i6_transfer hI6k ⟨fun _ hp => by simp at hp, fun _ hp => by simp at hp⟩
      (proof_i6_stage_back ctx fun _ _ h => by cases h)⟩
  | begin =>
    obtain ⟨-, L₀, p, p', -, hLs, -, hct, hLs'⟩ := ctx.el
    subst hLs
    have hext : ∃ Lx : List (RdL M sem E G F c τ Jr), Ls' = L₀ ++ p' :: Lx ∧
        ∀ q ∈ Lx, ∃ (g : Part 𝔸 W Fml)
          (q₀ : LibSt 𝔸 S W Fml Y (Env.roundEnv M sem E F).Q) (sn : Finset 𝔸),
          q.2.x = LzSt.start S Y g q₀ sn := by
      rcases hLs' with h | ⟨pn, h, hpn, -⟩
      · exact ⟨[], h, by simp⟩
      · refine ⟨[pn], h, fun q hq => ?_⟩
        rw [List.mem_singleton] at hq
        subst hq
        exact ⟨_, _, _, hpn.x⟩
    obtain ⟨Lx, hLx, hxs⟩ := hext
    subst hLx
    obtain ⟨h1, h2⟩ := proof_i6_begin_rounds hK hct (fun q hq => hfw q (by simp [hq])) hT hT' hxs hI6
    exact ⟨h1, proof_i6_transfer hI6k h2 (proof_i6_stage_back ctx fun _ _ h => by cases h)⟩

end

end SSA.V7f394f5c.SC.Pool
