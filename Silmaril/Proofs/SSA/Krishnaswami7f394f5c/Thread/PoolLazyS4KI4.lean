module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI4.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI4
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.start bdPerm bdPerm_apply_of)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (OwnSided RdL S4I2 S4I2k S4I3 S4I6)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv IsTake)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn LzSt.noFree)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain roundF slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem RawChain.proof_snoc {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ g₂ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : RawChain sem σ g σ₁ g₁) (hl : IsTake l)
    (hm : Move sem σ₁ g₁ l σ₂ g₂) : RawChain sem σ g σ₂ g₂ := by
  induction h with
  | nil => exact .cons hl hm .nil
  | cons hl' hm' _ ih => exact .cons hl' hm' (ih hm)

theorem RGet.proof_reach {σ : Cfg 𝔸 S W Fml X} {g q : Part 𝔸 W Fml} {m m' : 𝔸}
    (h : RGet sem σ g m q) (hm : m' ∈ q.2.2.1.dom) : RReach sem σ g m' := by
  obtain ⟨σ₂, σ₃, g₂, g₃, hch, hmv⟩ := h
  refine ⟨σ₃, g₃, RawChain.proof_snoc hch (l := .node (.acquire m q)) trivial hmv, ?_⟩
  cases hmv with
  | node hact _ =>
    have ht := hact.tact_of_plain trivial
    cases ht with
    | acquire _ _ _ _ _ _ _ hj =>
      rw [FMap.join_dom (part_join_iff.1 hj).2.2.1]
      exact Finset.mem_union_right _ hm

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

theorem proof_fwdW_backInv_of_lk (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hl : x.pool.lk.val ℓ = some e) :
    BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env) := by
  rcases hat.phase with ⟨-, g, sn, hx, -⟩ | ⟨-, -, hI⟩
  · exfalso
    rw [hx] at hl
    simp [LzSt.start, Tbl.nil] at hl
  · exact hI

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem proof_bdPerm_stand : ∀ {L : List (𝔸 × 𝔸)} {A : Finset 𝔸}, (∀ b ∈ L, b.1 ∈ A) →
    (∀ b ∈ L, b.2 ∉ A) → (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
    ∀ {w u : 𝔸}, (w, u) ∈ L → bdPerm L w = u
  | [], _, _, _, _, _, _, _, hb => by simp at hb
  | b :: L, A, h1, h2, hf, hs, w, u, hb => by
    have e : bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L := by simp [bdPerm]
    rw [e, FinPerm.mul_apply]
    simp only [List.map_cons, List.nodup_cons] at hf hs
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [bdPerm_apply_of (a := w)
        (fun c hc hcw => hf.1 (List.mem_map.2 ⟨c, hc, hcw⟩))
        (fun c hc hcw => h2 c (List.mem_cons_of_mem _ hc)
          (by rw [hcw]; exact h1 _ List.mem_cons_self))]
      exact FinPerm.swap_apply_left _ _
    · rw [proof_bdPerm_stand (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) hf.2 hs.2 hb]
      refine FinPerm.swap_apply_of_ne_of_ne ?_ ?_
      · intro h
        exact h2 _ (List.mem_cons_of_mem _ hb) (h ▸ h1 _ List.mem_cons_self)
      · intro h
        exact hs.1 (h ▸ List.mem_map_of_mem (f := Prod.snd) hb)

theorem proof_fwdW_bdPerm_stand (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hI : BackInv (Q := E₀.Q) sem own G gh l.1 l.2.1 (LzSt.noFree x)
      ((Env.liberal M sem E₀ F).part x.env) (E₀.part x.env.env))
    {w u : 𝔸} (hb : (w, u) ∈ pre) : bdPerm pre w = u :=
  proof_bdPerm_stand (A := x.seen) (fun b hb => hI.seenWait (hat.proph.wait b hb))
    (fun b hb => hat.proph.seen b hb) hat.preFst hat.proph.nodup hb

theorem proof_mem_supp_smul_of {X : Type u} [Nominal 𝔸 X] {y : X} {a : 𝔸} (π : FinPerm 𝔸)
    (h : a ∈ supp (𝔸 := 𝔸) y) : π a ∈ supp (𝔸 := 𝔸) (π • y) := by
  rw [mem_supp_smul, FinPerm.inv_apply_self]
  exact h

theorem proof_noExp_of_name (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hat : FwdAt M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hname : ∀ g₀ : Part 𝔸 W Fml,
      BigJoin (l.2.1.part ((Env.liberal M sem E₀ F).part x.env))
        (l.2.1.slots.filter fun i => slotOwn i) g₀ →
      ∀ (ℓ : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), x.pool.lk.val ℓ = some (R, .free p) →
      ℓ ∉ x.priv → ¬ Disjoint (Lbl.release ℓ p : SSA.Pool.Lbl 𝔸 W Fml).names (x.wait ∪ x.env.free) →
      RGet sem r.2.1 (θ⁻¹ • g₀) (θ⁻¹ (bdPerm pre ℓ)) (θ⁻¹ • bdPerm pre • p) → False) :
    NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x := by
  intro g₀ g' σ' hBJ hch ℓ hℓ hnh hcell
  obtain ⟨ℓ₁, R, p, hl, hP, hR⟩ := hP1 hat.toFwdAtW g₀ g' σ' hBJ hch ℓ hℓ hnh hcell
  have hc := hat.dirty ℓ₁ R p hl hP
  clear hl hP hch hcell hnh hℓ
  induction hc with
  | name hl hP hn => exact hname g₀ hBJ _ _ _ hl hP hn (hP2 hat.toFwdAtW g₀ hBJ _ _ _ hl hP hR)
  | @cell ℓ ℓ' R p hl hP hm _ ih =>
    apply ih
    refine RGet.proof_reach (hP2 hat.toFwdAtW g₀ hBJ _ _ _ hl hP hR) ?_
    exact FMap.mem_smul_dom.2 (FMap.mem_smul_dom.2 hm)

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

theorem proof_dark_mem_part {ℓ a : 𝔸} {p : Part 𝔸 W Fml}
    (ha : a ∈ (Lbl.release ℓ p : SSA.Pool.Lbl 𝔸 W Fml).names) (hne : a ≠ ℓ) : a ∈ supp (𝔸 := 𝔸) p := by
  simp only [Lbl.names, Finset.mem_union, Finset.mem_singleton] at ha
  exact ha.resolve_left hne

theorem proof_noExp_round (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (h2 : S4I2 M sem E G F Jr c c' τ t Ls) (h6 : S4I6 M sem E G F Jr c τ Ls)
    {L₁ L₂ : List (RdL M sem E G F c τ Jr)} {pj : RdL M sem E G F c τ Jr}
    (hL : Ls = L₁ ++ pj :: L₂)
    (ih : ∀ pi ∈ L₂, NoExp sem pi.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env)
      pi.2.pre pi.2.x) :
    NoExp sem pj.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pj.2.x.env)
      pj.2.pre pj.2.x := by
  have hmem : ∀ pi ∈ L₂, pi ∈ Ls := fun pi hpi => by
    rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpi)
  have hpj : pj ∈ Ls := by rw [hL]; exact List.mem_append_right _ List.mem_cons_self
  have hO := hFr.i1 pj hpj
  have hown := h6 L₁ L₂ pj hL
  have hpw : ∀ pi ∈ L₂, ∀ b ∈ pj.2.pre,
      NotGiven M sem G F c c' τ Jr t pi.1 pi.2 (pj.2.θ⁻¹ b.2) := by
    have h := h2
    rw [hL] at h
    exact (List.pairwise_cons.1 (List.pairwise_append.1 h).2.1).1
  refine proof_noExp_of_name hP1 hP2 hO.fwd ?_
  intro g₀ hBJ ℓ R p hl hP hn hg
  have hI := proof_fwdW_backInv_of_lk hO.fwd.toFwdAtW hl
  obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.1 hn
  rw [hO.free, Finset.union_empty] at ha2
  have hne : a ≠ ℓ := by
    rintro rfl
    exact Finset.disjoint_left.1 hI.ownWait
      (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl)) ha2
  have hap := proof_dark_mem_part ha1 hne
  obtain ⟨w', hw⟩ := hO.fwd.every a ha2
  have hbd := proof_fwdW_bdPerm_stand hO.fwd.toFwdAtW hI hw
  obtain ⟨pi, hpi, hside⟩ := hown.1 ℓ (FMap.mem_dom_of_eq_some hl)
    (fun e he => by rw [hl] at he; cases he; rfl)
  have hng := hpw pi hpi _ hw
  obtain ⟨-, -, -, -, -, -, hD, -⟩ := hng
  have hfix : pi.2.θ (pj.2.θ⁻¹ w') = pj.2.θ⁻¹ w' := (hFr.i1 pi (hmem pi hpi)).fixD _ hD
  refine hP3 H t ot u Ls r hFr hTk hRc L₁ L₂ pj hL pi hpi (ih pi hpi) g₀ hBJ _ _ hg hside
    (pj.2.θ⁻¹ (bdPerm pj.2.pre a)) (proof_mem_supp_smul_of _ (proof_mem_supp_smul_of _ hap)) ?_
  rw [hbd, hfix]
  exact hpw pi hpi _ hw

theorem proof_noExp_stage (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (h2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (h3 : S4I3 M sem E G F Jr c c' τ t θ x.env.free Ls)
    (h6k : OwnSided M sem E G F Jr c τ θ pre x Ls.tail)
    (ih : ∀ pi ∈ Ls.tail, NoExp sem pi.2.l.2.1
      ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part pi.2.x.env)
      pi.2.pre pi.2.x) :
    NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x := by
  refine proof_noExp_of_name hP1 hP2 hat ?_
  intro g₀ hBJ ℓ R p hl hP hn hg
  have hI := proof_fwdW_backInv_of_lk hat.toFwdAtW hl
  obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.1 hn
  obtain ⟨pi, hpi, hside⟩ := h6k.1 ℓ (FMap.mem_dom_of_eq_some hl)
    (fun e he => by rw [hl] at he; cases he; rfl)
  have hpiL : pi ∈ Ls := List.mem_of_mem_tail hpi
  have hcarry := hP4 H t ot u Ls θ pre gh x r l hFr hTk hRc hat pi hpi (ih pi hpi) g₀ hBJ _ _ hg
    hside
  rcases Finset.mem_union.1 ha2 with hw | hf
  · have hne : a ≠ ℓ := by
      rintro rfl
      exact Finset.disjoint_left.1 hI.ownWait
        (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl)) hw
    have hap := proof_dark_mem_part ha1 hne
    obtain ⟨w', hb⟩ := hat.every a hw
    have hbd := proof_fwdW_bdPerm_stand hat.toFwdAtW hI hb
    have hng := h2k pi hpi _ hb
    obtain ⟨-, -, -, -, -, -, hD, -⟩ := hng
    have hfix : pi.2.θ (θ⁻¹ w') = θ⁻¹ w' := (hFr.i1 pi hpiL).fixD _ hD
    refine hcarry (θ⁻¹ (bdPerm pre a)) (proof_mem_supp_smul_of _ (proof_mem_supp_smul_of _ hap)) ?_
    rw [hbd, hfix]
    exact h2k pi hpi _ hb
  · have hne : a ≠ ℓ := by
      rintro rfl
      have hlk := hI.cpLk a R p hl hP
      exact Finset.disjoint_left.1 hat.keyFree
        (by simp [FMap.mem_dom_of_eq_some hlk]) hf
    have hap := proof_dark_mem_part ha1 hne
    have hbd : bdPerm pre a = a :=
      hat.proph.fix (hat.freeSeen hf) (Finset.disjoint_left.1 hat.freeWait hf)
    refine hcarry (θ⁻¹ (bdPerm pre a)) (proof_mem_supp_smul_of _ (proof_mem_supp_smul_of _ hap)) ?_
    rw [hbd]
    exact h3 pi hpiL _ (by rw [FinPerm.apply_inv_self]; exact hf)

theorem proof_s4I4_state (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r)
    (hTk : S4TokIn u.2.1) (hRc : S4RestCut M sem E G F Jr c τ Ls)
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l)
    (h2 : S4I2 M sem E G F Jr c c' τ t Ls)
    (h2k : S4I2k M sem E G F Jr c c' τ t θ pre Ls.tail)
    (h3 : S4I3 M sem E G F Jr c c' τ t θ x.env.free Ls)
    (h6 : S4I6 M sem E G F Jr c τ Ls)
    (h6k : OwnSided M sem E G F Jr c τ θ pre x Ls.tail) :
    S4I4 M sem E G F Jr c τ Ls ∧ NoExp sem l.2.1 ((Env.liberal M sem E F).part x.env) pre x := by
  have key : ∀ (L₂ L₁ : List (RdL M sem E G F c τ Jr)), Ls = L₁ ++ L₂ → ∀ p ∈ L₂,
      NoExp sem p.2.l.2.1
        ((Env.liberal M sem (Env.roundEnv M sem E F) (roundF M sem E F)).part p.2.x.env)
        p.2.pre p.2.x := by
    intro L₂
    induction L₂ with
    | nil => intro _ _ p hp; exact absurd hp List.not_mem_nil
    | cons pj L₂ ihL =>
      intro L₁ hL
      have ih' := ihL (L₁ ++ [pj]) (by rw [hL]; simp)
      have hj := proof_noExp_round hP1 hP2 hP3 H hFr hTk hRc h2 h6 hL ih'
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hj
      · exact ih' p hp
  have hI4 : S4I4 M sem E G F Jr c τ Ls := fun p hp => key Ls [] rfl p hp
  exact ⟨hI4, proof_noExp_stage hP1 hP2 hP4 H hFr hTk hRc hat h2k h3 h6k
    fun pi hpi => hI4 pi (List.mem_of_mem_tail hpi)⟩

theorem proof_s4DkI4Ok_of (hP1 : S4ChRealOk (Y := Y) M sem own) (hP2 : S4ChAcqOk (Y := Y) M sem own)
    (hP3 : S4CarryOk' M sem E own G Rs F Jr J J' sd c c' τ)
    (hP4 : S4CarryKOk' M sem E own G Rs F Jr J J' sd c c' τ) :
    S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ := by
  intro kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l' hC h2 h2k h3 _h5 h6 h6k hcut
  exact proof_s4I4_state hP1 hP2 hP3 hP4 hC.hyp hC.fr' hcut.tokIn hcut.restCut hC.fwd' h2 h2k h3 h6 h6k

end

end SSA.V7f394f5c.SC.Pool
