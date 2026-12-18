module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChReal.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Side
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (mh_eact_lk_cases)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv TakeChain.nil sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn TakesPool sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool (roundF roundRs)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_i3s_chRel {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E₀.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) :
    ChRel θ⁻¹ l.2.1.toTbl r.2.1.toTbl := by
  rcases hat.phase with ⟨-, g, sn, hx, -, -⟩ | ⟨-, -, hI⟩
  · have hp : x.pool = (LzSt.start S Y g x.env sn).pool := congrArg LzSt.pool hx
    have hk : x.park = (LzSt.start S Y g x.env sn).park := congrArg LzSt.park hx
    simp only [LzSt.start] at hp hk
    have hpk : x.park.2.2.1.dom = ∅ ∧ x.park.2.1.dom = ∅ := by
      rw [hk]
      exact ⟨rfl, rfl⟩
    refine ⟨fun n e he _ => ?_, fun a Q p ha => ?_⟩
    · have h1 := hat.tbl.lk n
      have hn : (bdPerm pre • x.pool).lk.val n = none := by
        rw [hp]
        rfl
      have key : (θ • r.2.1).lk.val n = some e := by
        have h1' : (θ • r.2.1).lk.val n = _ := h1
        rw [h1', hn]
        simp only [hpk.1, Finset.notMem_empty, or_self, ite_false]
        exact he
      exact chr_val_of_smul key
    · have h1 := hat.tbl.th a
      have hn : a ∉ (bdPerm pre • x.pool).th.dom := by
        rw [hp]
        exact Finset.notMem_empty a
      have key : (θ • r.2.1).th.val a = some (Q, .stopped p) := by
        have h1' : (θ • r.2.1).th.val a = _ := h1
        rw [h1']
        simp only [hn, hpk.2, Finset.notMem_empty, or_self, ite_false]
        exact ha
      exact chr_val_of_smul key
  · exact fwdW_chRel hat hI

theorem proof_i3s_emove {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
    {q q' : L.Q} {acc : Bool} (h : (sys M sem L).move (D, σ, q) acc (D', σ', q')) :
    ∃ lb : MvLbl 𝔸 W Fml X, Move sem σ (L.part q) lb σ' (L.part q') ∧
      Fits sem σ' (L.part q') := by
  cases h with
  | mk _ _ hMove hFits _ => exact ⟨_, hMove, hFits⟩

theorem proof_i3s_move_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lb σ' g') {m : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (he : σ.lk.val m = some (R, .free r)) (hne : σ'.lk.val m ≠ σ.lk.val m) :
    lb = .node (.acquire m r) ∨ lb = .node (.destroy m r) := by
  cases h with
  | quiet _ => exact absurd rfl hne
  | cont _ _ _ => exact absurd rfl hne
  | node hact _ =>
    rcases mh_eact_lk_cases hact m with h1 | h1 | ⟨R', h1⟩ | ⟨r', rfl⟩ | ⟨r', rfl⟩
    · exact absurd h1 hne
    · change σ.lk.val m = none at h1
      rw [he] at h1
      cases h1
    · change σ.lk.val m = some (R', .held) at h1
      rw [he] at h1
      cases h1
    · obtain ⟨-, R'', h2⟩ := mh_eact_acquire hact
      change σ.lk.val m = some (R'', .free r') at h2
      rw [he] at h2
      cases h2
      exact Or.inl rfl
    · obtain ⟨-, R'', h2⟩ := mh_eact_destroy hact
      change σ.lk.val m = some (R'', .free r') at h2
      rw [he] at h2
      cases h2
      exact Or.inr rfl

theorem proof_i3s_tact_th {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (he : T.th.val a = some (Q, .stopped p)) (hne : T'.th.val a ≠ T.th.val a) :
    l = .join a p ∨ p = emp := by
  cases h with
  | fork a' Q' hn _ =>
    by_cases ha : a = a'
    · subst ha; rw [he] at hn; cases hn
    · exact absurd (FMap.val_insert_of_ne _ ha _) hne
  | stop a' Q' pq hr _ _ =>
    by_cases ha : a = a'
    · subst ha; rw [he] at hr; cases hr
    · exact absurd (FMap.val_insert_of_ne _ ha _) hne
  | join a' Q' pq _ hs _ =>
    by_cases ha : a = a'
    · subst ha; rw [he] at hs; cases hs; exact Or.inl rfl
    · exact absurd (FMap.val_erase_of_ne _ ha) hne
  | detach a' Q' e _ _ hs hp =>
    by_cases ha : a = a'
    · subst ha; rw [he] at hs; cases hs; exact Or.inr hp
    · exact absurd (FMap.val_erase_of_ne _ ha) hne
  | newlock => exact absurd rfl hne
  | acquire => exact absurd rfl hne
  | release => exact absurd rfl hne
  | destroy => exact absurd rfl hne

theorem proof_i3s_move_th {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g lb σ' g') {a : 𝔸} {Q : Fml} {p : Part 𝔸 W Fml}
    (he : σ.th.val a = some (Q, .stopped p)) (hne : σ'.th.val a ≠ σ.th.val a) :
    lb = .node (.join a p) ∨ p = emp := by
  cases h with
  | quiet _ => exact absurd rfl hne
  | cont _ _ _ => exact absurd rfl hne
  | node hact _ =>
    cases hact with
    | fork _ _ hT _ => exact (proof_i3s_tact_th hT he hne).imp (fun h => by cases h) id
    | stop _ _ _ _ hr hT =>
      exact (proof_i3s_tact_th hT he hne).imp (fun h => by cases h) id
    | gone => exact absurd rfl hne
    | node _ hT => exact (proof_i3s_tact_th hT he hne).imp (fun h => by rw [h]) id

theorem proof_i3s_rtg_acc {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a false b) v w) :
    Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨false, hab⟩

theorem proof_i3s_first_lk {L : SSA.Pool.Env 𝔸 W Fml X} (n m : 𝔸)
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w)
    (hin : m ∈ v.2.1) :
    (m ∈ w.2.1 ∧ w.1.2.1.lk.val m = v.1.2.1.lk.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.1 ∧
        a.1.2.1.lk.val m = v.1.2.1.lk.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.lk.val m ≠ a.1.2.1.lk.val m := by
  suffices H : ((sdDark M sem L n).Reach v w ∧ m ∈ w.2.1 ∧
      w.1.2.1.lk.val m = v.1.2.1.lk.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.1 ∧
        a.1.2.1.lk.val m = v.1.2.1.lk.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.lk.val m ≠ a.1.2.1.lk.val m by
    rcases H with ⟨-, h1, h2⟩ | hex
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr hex
  induction h with
  | refl => exact Or.inl ⟨Sys.Reach.refl _, hin, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hR, h1, h2⟩ | hex
    · obtain ⟨acc, hm⟩ := hbc
      by_cases hc : c.1.2.1.lk.val m = b.1.2.1.lk.val m
      · exact Or.inl ⟨hR.trans (Sys.Reach.move (sdDark_move_of n hm)),
          (hm.2.1 m).2 ⟨h1, hc⟩, hc.trans h2⟩
      · exact Or.inr ⟨b, c, acc, hR, h1, h2, hm, hc⟩
    · exact Or.inr hex

theorem proof_i3s_first_th {L : SSA.Pool.Env 𝔸 W Fml X} (n m : 𝔸)
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => ∃ acc, (sdSys M sem L).move a acc b) v w)
    (hin : m ∈ v.2.2) :
    (m ∈ w.2.2 ∧ w.1.2.1.th.val m = v.1.2.1.th.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.2 ∧
        a.1.2.1.th.val m = v.1.2.1.th.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.th.val m ≠ a.1.2.1.th.val m := by
  suffices H : ((sdDark M sem L n).Reach v w ∧ m ∈ w.2.2 ∧
      w.1.2.1.th.val m = v.1.2.1.th.val m) ∨
      ∃ a b acc, (sdDark M sem L n).Reach v a ∧ m ∈ a.2.2 ∧
        a.1.2.1.th.val m = v.1.2.1.th.val m ∧ (sdSys M sem L).move a acc b ∧
        b.1.2.1.th.val m ≠ a.1.2.1.th.val m by
    rcases H with ⟨-, h1, h2⟩ | hex
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr hex
  induction h with
  | refl => exact Or.inl ⟨Sys.Reach.refl _, hin, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hR, h1, h2⟩ | hex
    · obtain ⟨acc, hm⟩ := hbc
      by_cases hc : c.1.2.1.th.val m = b.1.2.1.th.val m
      · exact Or.inl ⟨hR.trans (Sys.Reach.move (sdDark_move_of n hm)),
          (hm.2.2 m).2 ⟨h1, hc⟩, hc.trans h2⟩
      · exact Or.inr ⟨b, c, acc, hR, h1, h2, hm, hc⟩
    · exact Or.inr hex

end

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

theorem proof_i3MvSideOk : I3MvSideOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr p hp K O' h k hN
  obtain ⟨_D, _σr, _σr', _q, _q', _B, _N, _lb, _z, acc, s, -, -, -, -, -, -, -, -, hmv, -, hch,
    -⟩ := h.mv
  obtain ⟨sN, hsub, hsupp, -, himg⟩ := (h.fwd : OLRd.Fwd own p.2).toFwdAtW.names
  have hag : ∀ a ∈ sN, O'.θ a = p.2.θ a := fun a ha => h.θ a (hsub ha) (himg a ha)
  have hσ : O'.θ • p.2.r.2.1 = p.2.θ • p.2.r.2.1 := Supports.smul_eq_of_eqOn hsupp hag
  have hRel := proof_i3s_chRel (h.fwd' : OLRd.Fwd own O').toFwdAtW
  have hrt : Relation.ReflTransGen
      (fun a b => ∃ acc, (sdSys M sem (Env.lazyOf M sem (Env.roundEnv M sem E F) G
        (roundRs G c τ Jr) (roundF M sem E F))).move a acc b)
      (p.2.l, p.2.PL, p.2.PT) (O'.l, O'.PL, O'.PT) := by
    refine Relation.ReflTransGen.head ⟨acc, hmv⟩ ?_
    exact proof_i3s_rtg_acc (kmv_rtg_left hch)
  refine ⟨fun ℓ en he he' hk hside => ?_, fun a en he he' hk hside => ?_⟩
  · obtain ⟨R, le⟩ := en
    cases le with
    | held => simp [LockE.part, supp_emp] at hk
    | free r0 =>
      have hℓ : ℓ ∈ sN := (Tbl.supports_lk (Cfg.supports_tbl hsupp) he).1
      have hθℓ := hag ℓ hℓ
      have h2 : (p.2.θ • p.2.r.2.1).lk.val (p.2.θ ℓ) =
          some (p.2.θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) :=
        FMap.smul_val_of_some _ he
      have hθe : O'.θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml)) =
          p.2.θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml)) := by
        have h1 : (O'.θ • p.2.r.2.1).lk.val (O'.θ ℓ) =
            some (O'.θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        rw [hσ, hθℓ, h2] at h1
        exact (Option.some.inj h1).symm
      have hl0 : p.2.l.2.1.lk.val (p.2.θ ℓ) = some (p.2.θ • R, .free (p.2.θ • r0)) := by
        rw [hside.2, h2]
        rfl
      rcases proof_i3s_first_lk (p.2.θ k) (p.2.θ ℓ) hrt hside.1 with ⟨-, hf⟩ |
          ⟨⟨⟨D₁, σ₁, q₁⟩, PL₁, PT₁⟩, ⟨⟨D₂, σ₂, q₂⟩, PL₂, PT₂⟩, acc', hR, hin, hv, hm, hne⟩
      ·
        have hf' : O'.l.2.1.toTbl.lk.val (p.2.θ ℓ) =
            some (p.2.θ • ((R, .free r0) : Fml × LockE (Part 𝔸 W Fml))) := by
          rw [hf, hl0]
          rfl
        have h3 := hRel.1 _ _ hf' (by rfl)
        rw [← hθℓ, FinPerm.inv_apply_self, ← hθe, inv_smul_smul] at h3
        exact he' h3
      · dsimp only at hin hv hm hne
        rw [hl0] at hv
        obtain ⟨lb', hMove, hFits⟩ := proof_i3s_emove hm.1
        have hlb := proof_i3s_move_lk hMove hv hne
        have htk : TakesPool PL₁ PT₁ lb' := by
          rcases hlb with rfl | rfl <;> exact hin
        have hg : p.2.θ k ∈ lb'.given := by
          have hk' : p.2.θ k ∈ supp (𝔸 := 𝔸) (p.2.θ • r0) := mem_supp_smul_of _ hk
          rcases hlb with rfl | rfl <;> exact hk'
        exact s4GivenReachOk H t ot u Ls r hFr p hp (p.2.θ k) hN D₁ σ₁ σ₁ σ₂ q₁ _ _ PL₁ PT₁
          PL₁ PT₁ lb' hR TakeChain.nil hMove hFits htk hg
  · obtain ⟨Q, te⟩ := en
    cases te with
    | running => simp [ThrE.part, supp_emp] at hk
    | stopped p0 =>
      have ha : a ∈ sN := (Tbl.supports_th (Cfg.supports_tbl hsupp) he).1
      have hθa := hag a ha
      have h2 : (p.2.θ • p.2.r.2.1).th.val (p.2.θ a) =
          some (p.2.θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml))) :=
        FMap.smul_val_of_some _ he
      have hθe : O'.θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) =
          p.2.θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) := by
        have h1 : (O'.θ • p.2.r.2.1).th.val (O'.θ a) =
            some (O'.θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml))) :=
          FMap.smul_val_of_some _ he
        rw [hσ, hθa, h2] at h1
        exact (Option.some.inj h1).symm
      have hl0 : p.2.l.2.1.th.val (p.2.θ a) = some (p.2.θ • Q, .stopped (p.2.θ • p0)) := by
        rw [hside.2, h2]
        rfl
      rcases proof_i3s_first_th (p.2.θ k) (p.2.θ a) hrt hside.1 with ⟨-, hf⟩ |
          ⟨⟨⟨D₁, σ₁, q₁⟩, PL₁, PT₁⟩, ⟨⟨D₂, σ₂, q₂⟩, PL₂, PT₂⟩, acc', hR, hin, hv, hm, hne⟩
      · have hf' : O'.l.2.1.toTbl.th.val (p.2.θ a) =
            some (p.2.θ • Q, .stopped (p.2.θ • p0)) := by
          rw [hf, hl0]
        have h3 := hRel.2 _ _ _ hf'
        have h4 : ((p.2.θ • Q, .stopped (p.2.θ • p0)) : Fml × ThrE (Part 𝔸 W Fml)) =
            p.2.θ • ((Q, .stopped p0) : Fml × ThrE (Part 𝔸 W Fml)) := rfl
        rw [h4, ← hθa, FinPerm.inv_apply_self, ← hθe, inv_smul_smul] at h3
        exact he' h3
      · dsimp only at hin hv hm hne
        rw [hl0] at hv
        obtain ⟨lb', hMove, hFits⟩ := proof_i3s_emove hm.1
        have hk' : p.2.θ k ∈ supp (𝔸 := 𝔸) (p.2.θ • p0) := mem_supp_smul_of _ hk
        rcases proof_i3s_move_th hMove hv hne with rfl | hemp
        · exact s4GivenReachOk H t ot u Ls r hFr p hp (p.2.θ k) hN D₁ σ₁ σ₁ σ₂ q₁ _ _ PL₁ PT₁
            PL₁ PT₁ _ hR TakeChain.nil hMove hFits hin hk'
        · rw [hemp, supp_emp] at hk'
          exact absurd hk' (Finset.notMem_empty _)

end

end SSA.V7f394f5c.SC.Pool
