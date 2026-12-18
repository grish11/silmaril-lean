module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KSideTok.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KKeepSt
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm)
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

theorem proof_kst_own_lk_fix (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : x.pool.lk.val a = some e) : bdPerm pre a = a := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx] at he
    simp [LzSt.start, Tbl.nil] at he
  · obtain ⟨R, le⟩ := e
    have hs : a ∈ x.seen := (Tbl.supports_lk (Cfg.supports_tbl hB.seenPool) he).1
    exact hat.proph.fix hs fun hw => Finset.disjoint_left.1 hB.ownWait
      (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some he)) hw

theorem proof_kst_cp_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸} {R : Fml}
    {p : Part 𝔸 W Fml} (he : x.pool.lk.val a = some (R, .free p)) (ha : a ∉ x.priv) :
    l.2.1.lk.val a = some (R, .held) := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx] at he
    simp [LzSt.start, Tbl.nil] at he
  · exact hB.cpLk a R p he ha

theorem proof_kst_park_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ x.park.2.2.1.dom) : ∃ R, l.2.1.lk.val a = some (R, .held) := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx] at ha
    simp [LzSt.start, part_emp] at ha
  · exact (hB.deadLk a ha).2

theorem proof_kst_park_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) {a : 𝔸}
    (ha : a ∈ x.park.2.1.dom) : ∃ Q, l.2.1.th.val a = some (Q, .running) := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hB⟩
  · rw [hx] at ha
    simp [LzSt.start, part_emp] at ha
  · exact (hB.deadTh a ha).2

theorem proof_kst_lk (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l') {m : 𝔸}
    (h : l.2.1.lk.val m = (θ • r.2.1).lk.val m) :
    l'.2.1.lk.val m = (θ' • r'.2.1).lk.val m := by
  have h1 := hat.tbl.lk m
  have h1' := hat'.tbl.lk m
  change (θ • r.2.1).lk.val m = _ at h1
  change (θ' • r'.2.1).lk.val m = _ at h1'
  rw [h1'] at ⊢
  rw [h1] at h
  cases hc : (bdPerm pre • x.pool).lk.val m with
  | none =>
    rw [hc] at h
    dsimp only at h ⊢
    by_cases hp : m ∈ x.park.2.2.1.dom
    · exfalso
      simp only [hp, or_true, ite_true] at h
      obtain ⟨R, hR⟩ := proof_kst_park_lk hat hp
      rw [hR] at h
      exact absurd h (by simp)
    · simp [hp]
  | some e =>
    rw [hc] at h
    dsimp only at h ⊢
    by_cases hq : m ∈ x.priv ∨ e.2.isHeld = false
    · exfalso
      simp only [hq, ite_true] at h
      have hnp : m ∉ x.priv := fwdW_priv_lk hat (FMap.mem_dom_of_eq_some h)
      have hfr : e.2.isHeld = false := hq.resolve_left hnp
      obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m :=
        ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
      rw [Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply] at hc
      obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 hc
      have hfix := proof_kst_own_lk_fix hat he₀
      rw [hfix] at h hnp
      obtain ⟨R, le⟩ := e₀
      cases le with
      | held => exact absurd hfr (by simp [LockE.isHeld])
      | free p =>
        rw [proof_kst_cp_lk hat he₀ hnp] at h
        exact absurd (Option.some.inj h) (by
          intro hh
          have := congrArg (fun e : Fml × LockE (Part 𝔸 W Fml) => e.2.isHeld) hh
          simp [LockE.isHeld] at this)
    · simp [hq]

theorem proof_kst_th (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hat' : FwdAtW M sem E own G Rs F τz d θ' pre gh' x r' l') {m : 𝔸}
    (h : l.2.1.th.val m = (θ • r.2.1).th.val m) :
    l'.2.1.th.val m = (θ' • r'.2.1).th.val m := by
  have h1 := hat.tbl.th m
  have h1' := hat'.tbl.th m
  change (θ • r.2.1).th.val m = _ at h1
  change (θ' • r'.2.1).th.val m = _ at h1'
  rw [h1'] at ⊢
  rw [h1] at h
  by_cases hd : m ∈ (bdPerm pre • x.pool).th.dom
  · exfalso
    obtain ⟨m₀, rfl⟩ : ∃ m₀, bdPerm pre m₀ = m :=
      ⟨(bdPerm pre)⁻¹ m, FinPerm.apply_inv_self _ _⟩
    have hd₀ : m₀ ∈ x.pool.th.dom := by
      rw [Cfg.smul_toTbl, Tbl.smul_th] at hd
      exact FMap.mem_smul_dom.1 hd
    have hpv : m₀ ∈ x.priv := hat.thPriv hd₀
    have hfix := mh_priv_fix hat hpv
    rw [hfix] at h hd
    simp only [hd, hpv, true_or, ite_true] at h
    obtain ⟨v, hv⟩ := FMap.mem_dom_iff.1 hd
    rw [hv] at h
    exact fwdW_priv_th hat (FMap.mem_dom_of_eq_some h) hpv
  · simp only [hd, ite_false] at h ⊢
    by_cases hp : m ∈ x.park.2.1.dom
    · exfalso
      simp only [hp, or_true, ite_true] at h
      obtain ⟨Q, hQ⟩ := proof_kst_park_th hat hp
      rw [hQ] at h
      exact absurd h (by simp)
    · simp [hp]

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

theorem proof_kst_theta {s : 𝔸} {O O' : OLRd M sem E G F c τ Jr} (hs : OLSt own s O O') {n : 𝔸}
    (hn : ∀ t : Finset 𝔸, Supports (↑t : Set 𝔸) O.r.2.1 → n ∈ t) : O'.θ n = O.θ n := by
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := hs.fwd.toFwdAtW.names
  have hnS := hn sN hsupp
  exact hs.θ n (hsub hnS) (himg n hnS)

theorem proof_olKeepStOk : OLKeepStOk sem M E own G F Jr c τ := by
  intro s O O' hs
  have hat := hs.fwd.toFwdAtW
  have hat' := hs.fwd'.toFwdAtW
  rw [hs.x, hs.pre] at hat'
  refine ⟨fun n hn hside => ?_, fun a ha hside => ?_⟩
  · obtain ⟨⟨R, le⟩, he⟩ := hn
    have hθ : O'.θ n = O.θ n := proof_kst_theta hs fun t ht =>
      (Tbl.supports_lk (Cfg.supports_tbl ht) he).1
    refine ⟨?_, ?_⟩
    · rw [hθ]
      exact (hs.lz.2.1 (O.θ n)).2 (Or.inl hside.1)
    · rw [hθ]
      exact proof_kst_lk hat hat' hside.2
  · obtain ⟨⟨Q, te⟩, he⟩ := ha
    have hθ : O'.θ a = O.θ a := proof_kst_theta hs fun t ht =>
      (Tbl.supports_th (Cfg.supports_tbl ht) he).1
    refine ⟨?_, ?_⟩
    · rw [hθ]
      exact (hs.lz.2.2 (O.θ a)).2 (Or.inl hside.1)
    · rw [hθ]
      exact proof_kst_th hat hat' hside.2

end

end SSA.V7f394f5c.SC.Pool
