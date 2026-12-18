module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHyp.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHypA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHyp
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm tkn)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_mh_held_of_smul {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml))
    (h : (π • e).2.isHeld = true) : e.2.isHeld = true := by
  obtain ⟨R, le⟩ := e
  cases le with
  | free p => exact absurd h Bool.false_ne_true
  | held => rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_mh_given_core (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q : (Env.goOn M sem E F (Tree.go c)).Q}
    {g' : Part 𝔸 W Fml}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hMv : Move sem σr q.2.1 (.node lab) σr' g') (hfit' : Fits sem σr' g')
    (hownL : ∀ (n : 𝔸) (r : Part 𝔸 W Fml), (lab = .acquire n r ∨ lab = .destroy n r) →
      ∀ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ n →
      (∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) → False)
    (hownT : ∀ (a : 𝔸) (pq : Part 𝔸 W Fml), lab = .join a pq →
      ∀ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml), x.pool.th.val a₀ = some (Q', .stopped p₀) →
      bdPerm pre a₀ = θ a → False) :
    Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml (Y ⊕ A))).given x.env.free := by
  have side : ∀ p ∈ Ls.head?, OLRd.LblSide p.2 lab →
      Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml (Y ⊕ A))).given x.env.free :=
    fun p hp hs => g1 H t ot u Ls θ pre gh x D σr σr' q g' l p lab hat hI hp hMv hfit' hs
  rcases mh_move_cases hMv with ⟨h, -⟩ | ⟨lab', T', h, -, hE⟩ | ⟨_, _, _, _, h⟩
  · cases h
  · obtain rfl : lab = lab' := MvLbl.node.inj h
    cases lab with
    | acquire n r =>
      obtain ⟨-, R, hlk⟩ := mh_eact_acquire hE
      rw [Finset.disjoint_left]
      intro k hk hkf
      have hk1 : k ∈ supp (θ • r) := by
        delta MvLbl.given at hk; delta Lbl.given at hk; simpa [MvLbl.smul_node, Lbl.smul_acquire] using hk
      have hk' : θ⁻¹ k ∈ supp r := mem_supp_smul.1 hk1
      have hkf' : θ (θ⁻¹ k) ∈ x.env.free := by rwa [FinPerm.apply_inv_self]
      rcases hI.i5.1 n (θ⁻¹ k) (R, .free r) hlk hk' hkf' with ⟨p, hp, hs⟩ | ⟨ℓ₀, hℓ₀, hbd, hfr⟩
      · exact Finset.disjoint_left.1 (side p hp hs) hk hkf
      · exact hownL n r (Or.inl rfl) ℓ₀ hℓ₀ hbd hfr
    | destroy n r =>
      obtain ⟨-, R, hlk⟩ := mh_eact_destroy hE
      rw [Finset.disjoint_left]
      intro k hk hkf
      have hk1 : k ∈ supp (θ • r) := by
        delta MvLbl.given at hk; delta Lbl.given at hk; simpa [MvLbl.smul_node, Lbl.smul_destroy] using hk
      have hk' : θ⁻¹ k ∈ supp r := mem_supp_smul.1 hk1
      have hkf' : θ (θ⁻¹ k) ∈ x.env.free := by rwa [FinPerm.apply_inv_self]
      rcases hI.i5.1 n (θ⁻¹ k) (R, .free r) hlk hk' hkf' with ⟨p, hp, hs⟩ | ⟨ℓ₀, hℓ₀, hbd, hfr⟩
      · exact Finset.disjoint_left.1 (side p hp hs) hk hkf
      · exact hownL n r (Or.inr rfl) ℓ₀ hℓ₀ hbd hfr
    | join a pq =>
      obtain ⟨-, Q, hth⟩ := mh_eact_join hE
      rw [Finset.disjoint_left]
      intro k hk hkf
      have hk1 : k ∈ supp (θ • pq) := by
        delta MvLbl.given at hk; delta Lbl.given at hk; simpa [MvLbl.smul_node, Lbl.smul_join] using hk
      have hk' : θ⁻¹ k ∈ supp pq := mem_supp_smul.1 hk1
      have hkf' : θ (θ⁻¹ k) ∈ x.env.free := by rwa [FinPerm.apply_inv_self]
      rcases hI.i5.2 a (θ⁻¹ k) (Q, .stopped pq) hth hk' hkf' with
        ⟨p, hp, hs⟩ | ⟨a₀, Q', p₀, hth₀, hbd⟩
      · exact Finset.disjoint_left.1 (side p hp hs) hk hkf
      · exact hownT a pq rfl a₀ Q' p₀ hth₀ hbd
    | fork => delta MvLbl.given; delta Lbl.given; simp [MvLbl.smul_node]
    | stop => delta MvLbl.given; delta Lbl.given; simp [MvLbl.smul_node]
    | detach => delta MvLbl.given; delta Lbl.given; simp [MvLbl.smul_node]
    | newlock => delta MvLbl.given; delta Lbl.given; simp [MvLbl.smul_node]
    | release => delta MvLbl.given; delta Lbl.given; simp [MvLbl.smul_node]
  · cases h

theorem proof_mh_env (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hfit' : Fits sem σr' q'.2.1)
    {l₀ : MvLbl 𝔸 W Fml Y} (hl : LRel NoRes lb l₀)
    (hbs : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') :
    CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free := by
  rcases mh_move_cases hMv with ⟨rfl, rfl⟩ | ⟨lab, T', rfl, rfl, hE⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, by delta MvLbl.given; simp⟩
  · cases hl
    obtain ⟨T₀, T₀', hE₀⟩ := mh_bsEnv_node hbs
    have hlibtok : ∀ n, n ∈ tkn ((Env.liberal M sem E F).part q.2.2) →
        θ n ∈ tkn ((Env.liberal M sem E F).part x.env) :=
      fun n h => mh_lib_tkn (r := (D, σr, q)) hat.toFwdAtW h
    refine ⟨⟨fun ℓ hℓ hfree => ?_, fun a ha =>
      absurd (hat.thPriv (Finset.mem_sdiff.1 ha).1) (Finset.mem_sdiff.1 ha).2⟩, ?_⟩
    · obtain ⟨hℓd, -⟩ := Finset.mem_sdiff.1 hℓ
      obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 hℓd
      obtain ⟨e', he', hfe'⟩ := mh_real_free (r := (D, σr, q)) hat.toFwdAtW he (hfree e he)
      have hθn : θ (θ⁻¹ (bdPerm pre ℓ)) = bdPerm pre ℓ := FinPerm.apply_inv_self θ _
      rw [← hθn, Cfg.smul_toTbl, Cfg.smul_toTbl, Tbl.smul_lk, Tbl.smul_lk, FMap.smul_val_apply,
        FMap.smul_val_apply]
      rcases mh_eact_lk_cases hE (θ⁻¹ (bdPerm pre ℓ)) with h | h | ⟨R, h⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact congrArg _ h
      · exact absurd (h.symm.trans he') (by simp)
      · obtain rfl := Option.some.inj (h.symm.trans he')
        exact absurd hfe' (by simp [LockE.isHeld])
      · have hn := hlibtok _ (mh_eact_acquire hE₀).1
        rw [hθn] at hn
        exact absurd hn (mh_noExp_lib hat.toFwdAtW hI.i4k hℓ hfree)
      · have hn := hlibtok _ (mh_eact_destroy hE₀).1
        rw [hθn] at hn
        exact absurd hn (mh_noExp_lib hat.toFwdAtW hI.i4k hℓ hfree)
    · refine proof_mh_given_core g1 H hat hI hMv hfit' ?_ ?_
      · intro n r hlab ℓ₀ hℓ₀ hbd hfr
        have hn : n ∈ tkn ((Env.liberal M sem E F).part q.2.2) := by
          rcases hlab with rfl | rfl
          · exact (mh_eact_acquire hE₀).1
          · exact (mh_eact_destroy hE₀).1
        have hθ := hlibtok n hn
        by_cases hp : ℓ₀ ∈ x.priv
        · rw [← hbd, mh_priv_fix hat.toFwdAtW hp] at hθ
          exact Finset.disjoint_left.1 hat.privTk hθ hp
        · rw [← hbd] at hθ
          exact mh_noExp_lib hat.toFwdAtW hI.i4k (Finset.mem_sdiff.2 ⟨hℓ₀, hp⟩) hfr hθ
      · intro a pq hlab a₀ Q' p₀ hth₀ hbd
        subst hlab
        have ha := hlibtok a (mh_eact_join hE₀).1
        have hp : a₀ ∈ x.priv := hat.thPriv (FMap.mem_dom_of_eq_some hth₀)
        rw [← hbd, mh_priv_fix hat.toFwdAtW hp] at ha
        exact Finset.disjoint_left.1 hat.privTk ha hp
  · exact (LRel.not_cont hl).elim

theorem proof_mh_thr (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g2 : S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hF : FitsAt sem σr q.2.1 z) (hmv : (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hfit' : Fits sem σr' q'.2.1)
    (lz : MvLbl 𝔸 W Fml (Y ⊕ A'))
    (hrs : RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q')
    (htk : TakesOut pre x (θ • lb))
    (hlz : LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz) :
    Disjoint lz.given x.env.free := by
  rcases mh_move_cases hMv with ⟨rfl, -⟩ | ⟨lab, T', rfl, -, hE⟩ | ⟨s, zz, rp, o, rfl⟩
  · rw [MvLbl.smul_quiet] at htk
    exact (htk : False).elim
  · rw [MvLbl.smul_node] at htk hlz
    cases hlz
    refine (show Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml (Y ⊕ A))).given x.env.free from
      proof_mh_given_core g1 H hat hI hMv hfit' ?_ ?_)
    · intro n r hlab ℓ₀ hℓ₀ hbd hfr
      obtain ⟨e₀, he₀⟩ := FMap.mem_dom_iff.1 hℓ₀
      have h1 : (bdPerm pre • x.pool).lk.val (θ n) = some (bdPerm pre • e₀) := by
        rw [← hbd]
        exact FMap.smul_val_of_some (bdPerm pre) he₀
      have hh : (bdPerm pre • e₀).2.isHeld = true := by
        rcases hlab with rfl | rfl
        · have htk' : ∀ e, (bdPerm pre • x.pool).lk.val (θ n) = some e →
              θ n ∉ x.priv ∧ e.2.isHeld = true := htk
          exact (htk' _ h1).2
        · have htk' : ∀ e, (bdPerm pre • x.pool).lk.val (θ n) = some e →
              θ n ∉ x.priv ∧ e.2.isHeld = true := htk
          exact (htk' _ h1).2
      have := proof_mh_held_of_smul _ _ hh
      rw [hfr e₀ he₀] at this
      exact Bool.false_ne_true this
    · intro a pq hlab a₀ Q' p₀ hth₀ hbd
      subst hlab
      have htk' : θ a ∉ (bdPerm pre • x.pool).th.dom := htk
      apply htk'
      rw [← hbd]
      exact FMap.mem_dom_of_eq_some (FMap.smul_val_of_some (bdPerm pre) hth₀)
  · exact g2 H t ot u Ls θ pre gh x D σr σr' q q' B N s zz rp o z l acc lz hat hI hF hmv hMv
      hfit' hrs hlz

theorem proof_mh_stop (g3 : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (a : 𝔸) (p : Part 𝔸 W Fml)
    (hrs : RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N (.node (.stop a p)) q') :
    θ a ∈ x.priv := by
  obtain ⟨κ, hκ⟩ := mh_rsThr_stop hrs
  have ha : a ∈ q.1.pool.dom := FMap.mem_dom_of_eq_some hκ
  by_cases hat' : a = t
  · subst hat'
    exact absurd hκ (g3 H a ot u Ls θ pre gh x D σr q l hat hI κ p)
  · exact hI.restPriv a ha hat'

theorem proof_s4MoveHypOk_of (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g2 : S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g3 : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls θ pre gh x D σr σr' q q' B N lb z l acc hat hI hF hmv hMv hfit' _ _ _ _ _
  refine ⟨fun l₀ hl hbs => proof_mh_env g1 H hat hI hMv hfit' hl hbs,
    fun lz hrs htk hlz => proof_mh_thr g1 g2 H hat hI hF hmv hMv hfit' lz hrs htk hlz,
    fun a p hrs hlb => ?_⟩
  subst hlb
  exact proof_mh_stop g3 H hat hI a p hrs

end

end SSA.V76b54c82.SC.Pool
