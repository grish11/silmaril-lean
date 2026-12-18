module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KMoveFr.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRetLink.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetLink
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt Rd)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp.round PreKn.keep PreLink.refl)
open _root_.SSA.V79f482db.SC.Pool (CopyKept Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (OLRd OpaqueRd olStart roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_step_lk_held {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {n : 𝔸} {R R' : Fml}
    (h0 : σ.lk.val n = some (R, .held)) (h1 : σ'.lk.val n = some (R', .held)) :
    σ'.lk.val n = σ.lk.val n := by
  cases h with
  | base => rfl
  | fork _ _ _ _ _ _ hT _ _ => cases hT; rfl
  | stop => rfl
  | stopRest => rfl
  | ret => rfl
  | join _ hT | detach _ hT => cases hT; rfl
  | newlock _ hT | acquire _ hT | release _ hT =>
    cases hT
    change (σ.toTbl.lk.insert _ _).val n = σ.lk.val n
    change (σ.toTbl.lk.insert _ _).val n = _ at h1
    rw [FMap.val_insert] at h1 ⊢
    split_ifs at h1 ⊢ with hn
    all_goals first | rfl | (simp at h1; done) | (subst hn; simp_all)
  | destroy _ hT =>
    cases hT
    change (σ.toTbl.lk.erase _).val n = _ at h1
    rw [FMap.val_erase] at h1
    split_ifs at h1 with hn
    exact FMap.val_erase_of_ne _ hn

theorem proof_step_th_run {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') {n : 𝔸} {Q Q' : Fml}
    (h0 : σ.th.val n = some (Q, .running)) (h1 : σ'.th.val n = some (Q', .running)) :
    σ'.th.val n = σ.th.val n := by
  cases h with
  | base => rfl
  | fork _ _ _ _ _ _ hT _ _ =>
    cases hT
    change (σ.toTbl.th.insert _ _).val n = σ.th.val n
    change (σ.toTbl.th.insert _ _).val n = _ at h1
    rw [FMap.val_insert] at h1 ⊢
    split_ifs at h1 ⊢ with hn
    all_goals first | rfl | (simp at h1; done) | (subst hn; simp_all)
  | stop =>
    change (σ.toTbl.th.insert _ (_, ThrE.stopped _)).val n = σ.th.val n
    change (σ.toTbl.th.insert _ (_, ThrE.stopped _)).val n = _ at h1
    rw [FMap.val_insert] at h1 ⊢
    split_ifs at h1 ⊢ with hn
    all_goals first | rfl | simp at h1
  | stopRest => rfl
  | ret => rfl
  | join _ hT | detach _ hT =>
    cases hT
    change (σ.toTbl.th.erase _).val n = σ.th.val n
    change (σ.toTbl.th.erase _).val n = _ at h1
    rw [FMap.val_erase] at h1 ⊢
    split_ifs at h1 ⊢ with hn
    rfl
  | newlock _ hT | acquire _ hT | release _ hT | destroy _ hT => cases hT; rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh gh' : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem val_none_of_not_mem {β : Type u} {m : FMap 𝔸 β} {a : 𝔸} (h : a ∉ m.dom) :
    m.val a = none := by
  cases hv : m.val a with
  | none => rfl
  | some b => exact absurd (FMap.mem_dom_of_eq_some hv) h

theorem proof_fwdW_tbl_keep (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l')
    (hT : (θ' • r'.2.1).toTbl = (θ • r.2.1).toTbl)
    {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (hst : Step M sem l.2.1 g s B N l'.2.1) :
    l'.2.1.toTbl = l.2.1.toTbl := by
  have hlk : ∀ m, l'.2.1.lk.val m = l.2.1.lk.val m := by
    intro m
    have h1 := hat.tbl.lk m
    have h1' := hat'.tbl.lk m
    change (θ • r.2.1).lk.val m = _ at h1
    change (θ' • r'.2.1).lk.val m = _ at h1'
    have hTm : (θ' • r'.2.1).lk.val m = (θ • r.2.1).lk.val m :=
      congrArg (fun T : Tbl 𝔸 W Fml => T.lk.val m) hT
    cases hc : (bdPerm pre • x.pool).lk.val m with
    | none =>
      rw [hc] at h1 h1'
      dsimp only at h1 h1'
      by_cases hp : m ∈ x.park.2.2.1.dom
      · obtain ⟨R, hR⟩ := kst_park_lk hat hp
        obtain ⟨R', hR'⟩ := kst_park_lk hat' hp
        exact proof_step_lk_held hst hR hR'
      · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
        rw [← h1, ← h1', hTm]
    | some e =>
      rw [hc] at h1 h1'
      dsimp only at h1 h1'
      by_cases hq : m ∈ x.priv ∨ e.2.isHeld = false
      · by_cases hpv : m ∈ x.priv
        · rw [val_none_of_not_mem fun h => fwdW_priv_lk hat' h hpv,
            val_none_of_not_mem fun h => fwdW_priv_lk hat h hpv]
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
        rw [← h1, ← h1', hTm]
  have hth : ∀ m, l'.2.1.th.val m = l.2.1.th.val m := by
    intro m
    have h1 := hat.tbl.th m
    have h1' := hat'.tbl.th m
    change (θ • r.2.1).th.val m = _ at h1
    change (θ' • r'.2.1).th.val m = _ at h1'
    have hTm : (θ' • r'.2.1).th.val m = (θ • r.2.1).th.val m :=
      congrArg (fun T : Tbl 𝔸 W Fml => T.th.val m) hT
    by_cases hd : m ∈ (bdPerm pre • x.pool).th.dom
    · obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m :=
        ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
      have hd₀ : m₀ ∈ x.pool.th.dom := by
        rw [Cfg.smul_toTbl, Tbl.smul_th] at hd
        exact FMap.mem_smul_dom.1 hd
      have hpv : m₀ ∈ x.priv := hat.thPriv hd₀
      rw [mh_priv_fix hat hpv]
      rw [val_none_of_not_mem fun h => fwdW_priv_th hat' h hpv,
        val_none_of_not_mem fun h => fwdW_priv_th hat h hpv]
    · simp only [hd, ite_false] at h1 h1'
      by_cases hp : m ∈ x.park.2.1.dom
      · obtain ⟨Q, hQ⟩ := kst_park_th hat hp
        obtain ⟨Q', hQ'⟩ := kst_park_th hat' hp
        exact proof_step_th_run hst hQ hQ'
      · simp only [hp, or_false, Finset.notMem_empty, ite_false] at h1 h1'
        rw [← h1, ← h1', hTm]
  calc l'.2.1.toTbl = ⟨l'.2.1.lk, l'.2.1.th⟩ := rfl
    _ = ⟨l.2.1.lk, l.2.1.th⟩ := by
      rw [FMap.ext_val (funext hlk), FMap.ext_val (funext hth)]
    _ = l.2.1.toTbl := rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_estep_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part v v') :
    ∃ (g : Part 𝔸 W Fml) (s : 𝔸) (B N : Finset 𝔸), Step M sem v.2.1 g s B N v'.2.1 := by
  cases h with
  | mk _ hst _ => exact ⟨_, _, _, _, hst⟩

theorem proof_copyKept_of_tbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Zr]
    {Q : Type u} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
    {x : LzSt 𝔸 S W Fml Y Q} {σr σr' : Cfg 𝔸 S W Fml Zr} (hT : σr'.toTbl = σr.toTbl) :
    CopyKept θ pre x σr σr' := by
  have h : (θ • σr').toTbl = (θ • σr).toTbl := by rw [Cfg.smul_toTbl, Cfg.smul_toTbl, hT]
  exact ⟨fun ℓ _ _ => congrArg (fun T : Tbl 𝔸 W Fml => T.lk.val (bdPerm pre ℓ)) h,
    fun a _ => congrArg (fun T : Tbl 𝔸 W Fml => T.th.val (bdPerm pre a)) h⟩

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

theorem proof_olSt_tbl_keep {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O')
    (hT : O'.r.2.1.toTbl = O.r.2.1.toTbl) : O'.l.2.1.toTbl = O.l.2.1.toTbl := by
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := hat.names
  have hθT : (O'.θ • O'.r.2.1).toTbl = (O.θ • O.r.2.1).toTbl := by
    rw [Cfg.smul_toTbl, Cfg.smul_toTbl, hT]
    have hfix : (O.θ⁻¹ * O'.θ) • O.r.2.1.toTbl = O.r.2.1.toTbl :=
      Cfg.supports_tbl hsupp _ fun a ha => by
        rw [FinPerm.mul_apply, hs.θ a (hsub ha) (himg a ha), FinPerm.inv_apply_self]
    calc O'.θ • O.r.2.1.toTbl = O.θ • ((O.θ⁻¹ * O'.θ) • O.r.2.1.toTbl) := by
          rw [smul_smul, mul_inv_cancel_left]
      _ = O.θ • O.r.2.1.toTbl := by rw [hfix]
  obtain ⟨g, s', B, N, hst⟩ := proof_estep_step hs.lz.1
  exact proof_fwdW_tbl_keep hat hat' hθT hst

theorem proof_frLinkStOk_of_copy (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t s : 𝔸}
    {e e' : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q)} {O : OLRd M sem E G F c τ Jr}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hok : OLOk M sem own G F c τ Jr t e O) (he1 : e'.1 = e.1)
    (hstep : (sys M sem
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c))).step O.r r')
    (hdat : ∃ (B N : Finset 𝔸) (z : Part 𝔸 W Fml),
      FitsAt sem O.r.2.1 O.r.2.2.2.1 z ∧ Step M sem O.r.2.1 O.r.2.2.2.1 s B N r'.2.1 ∧
      Disjoint B (O.r.1 ∪ supp (𝔸 := 𝔸) z.1) ∧ r'.1 = O.r.1 ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧
      r'.2.2 = O.r.2.2)
    (hopq : OpaqueRd M sem F c e'.2 r') (hcopy : CopyKept O.θ O.pre O.x O.r.2.1 r'.2.1)
    (hsafe : SafeActs M O.l.2.1) (hout : O.r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) :
    ∃ O' : OLRd M sem E G F c τ Jr, O'.r = r' ∧ OLSt own s O O' ∧
      OLOk M sem own G F c τ Jr t e' O' := by
  obtain ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩ := hdat

  obtain ⟨θ', gh', l', hl, hlenv, hag, hat'⟩ :=
    (H.s3 (Env.roundEnv M sem E F) G (roundRs G c τ Jr) (roundF M sem E F) Jr).1
      (FwdHyp.round H.fwd) O.θ O.pre O.gh O.x O.r r' O.l hok.fwd hstep hcopy hsafe hout

  let O' : OLRd M sem E G F c τ Jr :=
    { θ := θ', pre := O.pre, gh := gh', x := O.x, r := r', l := l',
      PL := O.PL ∪ fmapDiff O.l.2.1.lk l'.2.1.lk,
      PT := O.PT ∪ fmapDiff O.l.2.1.th l'.2.1.th, sn := O.sn }
  have hsd : (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G (roundRs G c τ Jr)
      (roundF M sem E F))).step (O.l, O.PL, O.PT) (O'.l, O'.PL, O'.PT) := by
    refine ⟨hl, fun ℓ => ?_, fun a => ?_⟩
    · show ℓ ∈ O.PL ∪ fmapDiff O.l.2.1.lk l'.2.1.lk ↔ _
      rw [Finset.mem_union, mem_fmapDiff]
    · show a ∈ O.PT ∪ fmapDiff O.l.2.1.th l'.2.1.th ↔ _
      rw [Finset.mem_union, mem_fmapDiff]
  have hrr : O.r.1 ⊆ r'.1 := sysStep_known_sub hstep
  have hll : O.l.1 ⊆ l'.1 := sysStep_known_sub hl
  have hDl : e.1.D ⊆ O.l.1 := sdReach_known_sub hok.run
  refine ⟨O', rfl, ?_, ?_⟩

  · exact ⟨hok.fwd, hat', ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩, hcopy, hsd, hlenv, rfl, rfl,
      rfl, hag⟩

  · have hst' : olStart M sem G F c τ Jr t e'.1 O'.sn = olStart M sem G F c τ Jr t e.1 O.sn := by
      rw [he1]
    refine
      { real := hopq
        fwd := hat'
        run := ?_
        free := hok.free
        fixD := fun a ha => ?_
        startD := by rw [he1]; exact hok.startD.trans hrr
        snD := by rw [he1]; exact hok.snD
        start := by rw [he1]; exact hok.start
        fit0 := by rw [he1]; exact hok.fit0
        preKn := (PreKn.keep (start := False) hok.preKn PreLink.refl hag hrr hll).1 }
    · rw [hst']
      exact Relation.ReflTransGen.tail hok.run (Or.inl hsd)
    · rw [he1] at ha
      have hθa : O.θ a = a := hok.fixD a ha
      show θ' a = a
      rw [hag a (hok.startD ha) (by rw [hθa]; exact hDl ha), hθa]

theorem proof_frLinkStOk_via_copy : FrLinkStOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t s e e' O r' hok he1 hstep hdat hopq hne hsafe hout
  obtain ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩ := hdat
  exact proof_frLinkStOk_of_copy H hok he1 hstep ⟨B, N, z, hfit, hSt, hdis, hr1, hr2⟩ hopq
    (copyKept_of_step (FwdAt.toFwdAtW hok.fwd) hne hSt) hsafe hout

theorem proof_frRetLinkOk : FrRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ := by
  intro H t e e₁ O r₁ hok hsafe hm hT
  obtain ⟨he1, hstep, hdat, hopq, hout⟩ := hm
  obtain ⟨O₁, hr, hs, hok₁⟩ := proof_frLinkStOk_of_copy H hok he1 hstep hdat hopq
    (proof_copyKept_of_tbl hT) hsafe hout
  refine ⟨O₁, hr, hs, proof_olSt_tbl_keep hs (by rw [hr]; exact hT), hok₁⟩

theorem proof_mfRetLinkOk : MFRetLinkOk sem M E own G Rs F Jr J J' sd c c' τ :=
  fun H t e e₁ O r₁ hok _ hsafe hm hT => proof_frRetLinkOk H t e e₁ O r₁ hok hsafe hm hT

end

end SSA.V7f394f5c.SC.Pool
