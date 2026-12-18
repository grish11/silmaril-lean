module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Dark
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
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem proof_i3d_none {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∉ m.dom) : m.val a = none := by
  cases hv : m.val a with
  | none => rfl
  | some b => exact absurd (FMap.mem_dom_of_eq_some hv) h

theorem proof_i3d_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1)
    {m : 𝔸} (hne : l'.2.1.lk.val m ≠ l.2.1.lk.val m) :
    l.2.1.lk.val m = (θ • r.2.1).lk.val m ∧ l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m := by
  have h1 := hat.tbl.lk m
  have h1' := hat'.tbl.lk m
  change (θ • r.2.1).lk.val m = _ at h1
  change (θ' • r'.2.1).lk.val m = _ at h1'
  cases hc : (bdPerm pre • x.pool).lk.val m with
  | none =>
    rw [hc] at h1 h1'
    dsimp only at h1 h1'
    by_cases hp : m ∈ x.park.2.2.1.dom
    · obtain ⟨R, hR⟩ := kst_park_lk hat hp
      obtain ⟨R', hR'⟩ := kst_park_lk hat' hp
      exact absurd (step_lk_held hst hR hR') hne
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
      exact ⟨h1.symm, h1'.symm⟩
  | some e =>
    rw [hc] at h1 h1'
    dsimp only at h1 h1'
    by_cases hq : m ∈ x.priv ∨ e.2.isHeld = false
    · exfalso
      apply hne
      by_cases hpv : m ∈ x.priv
      · rw [proof_i3d_none fun h => fwdW_priv_lk hat' h hpv,
          proof_i3d_none fun h => fwdW_priv_lk hat h hpv]
      · have hfr : e.2.isHeld = false := hq.resolve_left hpv
        obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m :=
          ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
        rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at hc
        obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 hc
        have hfix := kst_own_lk_fix hat he₀
        rw [hfix] at hpv ⊢
        obtain ⟨R, le⟩ := e₀
        cases le with
        | held => exact absurd hfr (by simp [LockE.isHeld])
        | free p => rw [kst_cp_lk hat he₀ hpv, kst_cp_lk hat' he₀ hpv]
    · simp only [hq, ite_false] at h1 h1'
      exact ⟨h1.symm, h1'.symm⟩

theorem proof_i3d_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1)
    {m : 𝔸} (hne : l'.2.1.th.val m ≠ l.2.1.th.val m) :
    l.2.1.th.val m = (θ • r.2.1).th.val m ∧ l'.2.1.th.val m = (θ' • r'.2.1).th.val m := by
  have h1 := hat.tbl.th m
  have h1' := hat'.tbl.th m
  change (θ • r.2.1).th.val m = _ at h1
  change (θ' • r'.2.1).th.val m = _ at h1'
  by_cases hd : m ∈ (bdPerm pre • x.pool).th.dom
  · exfalso
    apply hne
    obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m :=
      ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
    have hd₀ : m₀ ∈ x.pool.th.dom := by
      rw [Cfg.smul_toTbl, Tbl.smul_th] at hd
      exact FMap.mem_smul_dom.1 hd
    have hpv : m₀ ∈ x.priv := hat.thPriv hd₀
    rw [mh_priv_fix hat hpv]
    rw [proof_i3d_none fun h => fwdW_priv_th hat' h hpv, proof_i3d_none fun h => fwdW_priv_th hat h hpv]
  · simp only [hd, ite_false] at h1 h1'
    by_cases hp : m ∈ x.park.2.1.dom
    · obtain ⟨Q, hQ⟩ := kst_park_th hat hp
      obtain ⟨Q', hQ'⟩ := kst_park_th hat' hp
      exact absurd (step_th_run hst hQ hQ') hne
    · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
      exact ⟨h1.symm, h1'.symm⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_i3d_lock_part (π : FinPerm 𝔸) (le : LockE (Part 𝔸 W Fml)) :
    (π • le).part = π • le.part := by
  cases le with
  | free p => rfl
  | held => exact (NomSepAlg.smul_emp (𝔸 := 𝔸) π).symm

theorem proof_i3d_thr_part (π : FinPerm 𝔸) (te : ThrE (Part 𝔸 W Fml)) :
    (π • te).part = π • te.part := by
  cases te with
  | running => exact (NomSepAlg.smul_emp (𝔸 := 𝔸) π).symm
  | stopped p => rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {F : E.Q → Prop} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}

theorem proof_i3d_tbl {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') :
    (O'.θ • O.r.2.1).toTbl = (O.θ • O.r.2.1).toTbl := by
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := hs.fwd.toFwdAtW.names
  rw [Cfg.smul_toTbl, Cfg.smul_toTbl]
  have hfix : (O.θ⁻¹ * O'.θ) • O.r.2.1.toTbl = O.r.2.1.toTbl :=
    Cfg.supports_tbl hsupp _ fun a ha => by
      rw [FinPerm.mul_apply, hs.θ a (hsub ha) (himg a ha), FinPerm.inv_apply_self]
  calc O'.θ • O.r.2.1.toTbl = O.θ • ((O.θ⁻¹ * O'.θ) • O.r.2.1.toTbl) := by
        rw [smul_smul, mul_inv_cancel_left]
    _ = O.θ • O.r.2.1.toTbl := by rw [hfix]

theorem proof_i3StDarkOk : I3StDarkOk M sem E own G F c τ Jr := by
  intro t s e O O' hs _hO m hL hT
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  obtain ⟨g, s', B, N, hst⟩ := estep_step hs.lz.1
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := hat.names
  have hθT := proof_i3d_tbl hs
  refine ⟨fun ℓ' hℓ' hne en he hm => ?_, fun a' ha' hne en he hm => ?_⟩
  · obtain ⟨h0, h0'⟩ := proof_i3d_lk hat hat' hst hne
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, O.θ ℓ = ℓ' := ⟨O.θ⁻¹ ℓ', FinPerm.apply_inv_self _ _⟩
    have h0r := h0
    rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at h0r
    change O.l.2.1.lk.val (O.θ ℓ) = _ at he
    rw [he] at h0r
    obtain ⟨en₀, hr0, hen⟩ := Option.map_eq_some_iff.1 h0r.symm
    subst hen
    have hm0 : O.θ⁻¹ m ∈ supp (𝔸 := 𝔸) en₀.2.part := by
      have hm' : m ∈ supp (𝔸 := 𝔸) (O.θ • en₀.2).part := hm
      rw [proof_i3d_lock_part, mem_supp_smul] at hm'
      exact hm'
    refine hℓ' (hL ℓ en₀ hr0 (fun hr1 => hne ?_) hm0).1
    obtain ⟨R, le⟩ := en₀
    have hℓs : ℓ ∈ sN := (Tbl.supports_lk (Cfg.supports_tbl hsupp) hr0).1
    have hθℓ : O'.θ ℓ = O.θ ℓ := hs.θ ℓ (hsub hℓs) (himg ℓ hℓs)
    have hR : (O.θ • O.r.2.1).lk.val (O.θ ℓ) = (O'.θ • O.r.2.1).lk.val (O.θ ℓ) :=
      congrArg (fun T : Tbl 𝔸 W Fml => T.lk.val (O.θ ℓ)) hθT.symm
    rw [h0', h0, hR, ← hθℓ, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply,
      Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply, hr1, hr0]
  · obtain ⟨h0, h0'⟩ := proof_i3d_th hat hat' hst hne
    obtain ⟨a, rfl⟩ : ∃ a, O.θ a = a' := ⟨O.θ⁻¹ a', FinPerm.apply_inv_self _ _⟩
    have h0r := h0
    rw [Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply] at h0r
    change O.l.2.1.th.val (O.θ a) = _ at he
    rw [he] at h0r
    obtain ⟨en₀, hr0, hen⟩ := Option.map_eq_some_iff.1 h0r.symm
    subst hen
    have hm0 : O.θ⁻¹ m ∈ supp (𝔸 := 𝔸) en₀.2.part := by
      have hm' : m ∈ supp (𝔸 := 𝔸) (O.θ • en₀.2).part := hm
      rw [proof_i3d_thr_part, mem_supp_smul] at hm'
      exact hm'
    refine ha' (hT a en₀ hr0 (fun hr1 => hne ?_) hm0).1
    obtain ⟨Q, te⟩ := en₀
    have has : a ∈ sN := (Tbl.supports_th (Cfg.supports_tbl hsupp) hr0).1
    have hθa : O'.θ a = O.θ a := hs.θ a (hsub has) (himg a has)
    have hR : (O.θ • O.r.2.1).th.val (O.θ a) = (O'.θ • O.r.2.1).th.val (O.θ a) :=
      congrArg (fun T : Tbl 𝔸 W Fml => T.th.val (O.θ a)) hθT.symm
    rw [h0', h0, hR, ← hθa, Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply,
      Cfg.smul_toTbl, Tbl.smul_th, FMap.smul_val_apply, hr1, hr0]

end

end SSA.V7f394f5c.SC.Pool
