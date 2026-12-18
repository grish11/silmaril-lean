module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdOut.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwdRun.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwdRun
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V292a0645.SC.Pool (supports_lzOf)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt LzSt.seen_subset SafeActs bdPerm lzOf)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82 (Sys.Fut)
open _root_.SSA.V76b54c82.SC.Pool (KeepsInr LzInv RealTrOk cfg_atBot_smul goBQ goFQ lzBQ lzFQ
  lz_chain_gate lz_move_inv sfwKeep sfw_gate_chain_keep sfw_gate_chain_true sfw_gate_keep_or
  sfw_gate_move_keep sfw_gate_move_ok sfw_gate_move_proj sfw_gate_move_true sfw_gate_step)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z Zr : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {E : SSA.Pool.Env 𝔸 W Fml Y}
  [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)}
  {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem FwdAtW.proof_atBot (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hb : r.2.1.AtBot) :
    l.2.1.AtBot := by
  obtain ⟨t, p, ht⟩ := cfg_atBot_smul θ hb
  refine ⟨t, p, ?_⟩
  rw [hw.round.pool t, ht]
  simp [Tree.bot_bind]

theorem FwdAtW.proof_lzFQ (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) (b : Bool) :
    lzFQ F (l.1, l.2.1, (l.2.2, b)) := by
  refine ⟨⟨x, hw.st⟩, ?_⟩
  show F (lzOf l.2.2).env.env
  rw [hw.st]
  show F x.env.env
  rw [hw.env]
  exact hFeq θ hw.fixG _ hF

theorem FwdAtW.proof_lzBQ (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hb : r.2.2.1.AtBot ∨ r.2.2.2.2.pool.AtBot) (b : Bool) : lzBQ (l.1, l.2.1, (l.2.2, b)) := by
  show (lzOf l.2.2).pool.AtBot ∨ (lzOf l.2.2).env.pool.AtBot
  rw [hw.st]
  rcases hb with hb | hb
  · left
    obtain ⟨t, p, ht⟩ := cfg_atBot_smul θ hb
    have h2 : (bdPerm pre • x.pool).AtBot := ⟨t, p, by rw [← hw.rest.pool]; exact ht⟩
    have h3 := cfg_atBot_smul (bdPerm pre)⁻¹ h2
    rwa [inv_smul_smul] at h3
  · right
    show x.env.pool.AtBot
    rw [hw.env]
    exact cfg_atBot_smul θ hb

theorem FwdAtW.proof_lzInv (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hw : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) (hF : F r.2.2.2.2.env) :
    G ⊆ l.1 ∧ LzInv F G (lzOf l.2.2) := by
  suffices h : G ⊆ l.1 ∧ LzInv F G x by rw [hw.st]; exact h
  have hsup : Supports (↑l.1 : Set 𝔸) x := by
    have h := hw.knownL.state
    rw [hw.st] at h
    exact supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) h
  have hsl : x.seen ⊆ l.1 := LzSt.seen_subset (x := x) hsup
  have hFx : F x.env.env := by
    rw [hw.env]
    exact hFeq θ hw.fixG _ hF
  rcases hw.phase with ⟨-, g, sn, hx, -, hps⟩ | ⟨-, -, hbi⟩
  · have hs : x.seen = sn := (congrArg LzSt.seen hx).trans rfl
    have hwt : x.wait = ∅ := (congrArg LzSt.wait hx).trans rfl
    have hG : G ⊆ x.seen := hs ▸ hps.seen.2.1
    exact ⟨hG.trans hsl, hFx, hG, by rw [hwt]; exact Finset.disjoint_empty_right _⟩
  · obtain ⟨s, hGs, -, hss, hdis⟩ := hbi.libFix
    have hG : G ⊆ x.seen := hGs.trans hss
    exact ⟨hG.trans hsl, hFx, hG, Finset.disjoint_of_subset_left hGs hdis⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {X : Type u} [Nominal 𝔸 X] {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

variable {τ : A → X} {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}

theorem proof_fwd_lazy_fut
    {R : FinPerm 𝔸 → List (𝔸 × 𝔸) → BkGh 𝔸 → LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q → Prop}
    (hat : ∀ θ pre gh x r l, R θ pre gh x r l →
      FwdAt M sem E own G Rs F (Sum.map id τ) d θ pre gh x r l)
    (hstep : ∀ θ pre gh x r r' l, R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).step r r' → SafeActs M l.2.1 →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
        (l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre gh' x r' l')
    (hmove : ∀ θ pre gh x r r' l (acc : Bool), R θ pre gh x r l →
      (sys M sem (Env.goOn M sem E F d)).move r acc r' →
      (∀ (s : 𝔸) (z : Y ⊕ A) (p : Part 𝔸 W Fml), r.2.1.out.val s = some (z, p) → Jr z p) →
      r'.2.2.1.out = FMap.empty →
      (r.2.2.1.pool ≠ FMap.empty → r'.2.2.1.pool ≠ FMap.empty) →
      (r'.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
      ∃ (θ' : FinPerm 𝔸) (pre' : List (𝔸 × 𝔸)) (gh' : BkGh 𝔸)
        (x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
        (s l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q),
        (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc s ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Env.lazyOf M sem E G Rs F)).move a false b) s l' ∧
        (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧ R θ' pre' gh' x' r' l')
    (hcont : FwdContInlOk M sem τ d)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {l₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Env.lazyOf M sem E G Rs F).Q}
    (hsafe : ∀ l, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach l₀ l → SafeActs M l.2.1)
    {P : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Env.goOn M sem E F d).gate fun x => F x.2.2.env).Q → Prop}
    {θ₀ : FinPerm 𝔸} {pre₀ : List (𝔸 × 𝔸)} {gh₀ : BkGh 𝔸}
    {x₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r₀ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F d).Q}
    (h0 : R θ₀ pre₀ gh₀ x₀ r₀ l₀)
    (hfut : (Sys.Fut (sfwKeep ((sys M sem ((Env.goOn M sem E F d).gate fun x => F x.2.2.env)).into P)
      fun v v' => RealTrOk Jr (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1))) (goFQ F) goBQ
        (r₀.1, r₀.2.1, (r₀.2.2, false))) :
    (Sys.Fut (sys M sem ((Env.lazyOf M sem E G Rs F).gate fun q => F (lzOf q).env.env))) (lzFQ F) lzBQ
      (l₀.1, l₀.2.1, (l₀.2.2, false)) := by
  let Lz := Env.lazyOf M sem E G Rs F
  let okL : Lz.Q → Prop := fun q => F (lzOf q).env.env
  let okR : (Env.goOn M sem E F d).Q → Prop := fun x => F x.2.2.env
  let Kp := sfwKeep ((sys M sem ((Env.goOn M sem E F d).gate okR)).into P)
    fun v v' => RealTrOk Jr (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1)
  let Rel : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Env.goOn M sem E F d).gate okR).Q →
      Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × (Lz.gate okL).Q → Prop :=
    fun v w => ∃ θ pre gh x, R θ pre gh x (v.1, v.2.1, v.2.2.1) (w.1, w.2.1, w.2.2.1) ∧
      w.2.2.2 = v.2.2.2 ∧ (sys M sem Lz).Reach l₀ (w.1, w.2.1, w.2.2.1)
  have hchain : ∀ a b, Relation.ReflTransGen
      (fun a b => (sys M sem (Lz.gate okL)).move a false b) a b →
      (sys M sem (Lz.gate okL)).Reach a b :=
    fun _ _ h => Sys.rtg_mono (fun _ _ h => Or.inr ⟨false, h⟩) h
  have hchain' : ∀ a b, Relation.ReflTransGen (fun a b => (sys M sem Lz).move a false b) a b →
      (sys M sem Lz).Reach a b :=
    fun _ _ h => Sys.rtg_mono (fun _ _ h => Or.inr ⟨false, h⟩) h

  have T1 : ∀ v w v', Rel v w → Kp.step v v' →
      ∃ w', (sys M sem (Lz.gate okL)).step w w' ∧ Rel v' w' := by
    rintro ⟨D, σ, q, b⟩ ⟨Dl, σl, ql, bl⟩ ⟨D', σ', q', b'⟩ ⟨θ, pre, gh, x, hR, hb, hreach⟩
      ⟨⟨hs, -⟩, hok⟩
    obtain ⟨u', hs', hu'⟩ := (gate_sim (M := M) (sem := sem) (E₀ := Env.goOn M sem E F d)
      okR).step _ _ _ rfl hs
    have hbb : b' = b := gate_step_flag hs
    subst hu'
    obtain ⟨θ', gh', l', hl, -, -, hR'⟩ := hstep θ pre gh x _ _ _ hR hs' (hsafe _ hreach)
      fun h => hok.2.2.1 (hok.2.1 h)
    refine ⟨(l'.1, l'.2.1, (l'.2.2, bl)), sfw_gate_step (M := M) (sem := sem) _ bl hl,
      θ', pre, gh', x, hR', ?_, hreach.trans (Sys.Reach.step hl)⟩
    simp only at hb ⊢
    rw [hb, hbb]

  have T2 : ∀ v w v' (acc : Bool), Rel v w → Kp.move v acc v' →
      ∃ w₁ w', (sys M sem (Lz.gate okL)).move w acc w₁ ∧
        Relation.ReflTransGen
          (fun a b => (sys M sem (Lz.gate okL)).move a false b) w₁ w' ∧
        Rel v' w' := by
    rintro ⟨D, σ, q, b⟩ ⟨Dl, σl, ql, bl⟩ ⟨D', σ', q', b'⟩ acc ⟨θ, pre, gh, x, hR, hb, hreach⟩
      ⟨⟨hm, -⟩, hok⟩
    have hm' := sfw_gate_move_proj hm
    have hbb : b' = (b || acc) := gate_move_flag hm
    simp only at hb hbb hm'
    obtain ⟨θ', pre', gh', x', s, l', hls, hch, hθ, hR'⟩ :=
      hmove θ pre gh x _ _ _ acc hR hm' hok.2.2.2 hok.1 hok.2.1 hok.2.2.1
    have hreach' : (sys M sem Lz).Reach l₀ l' :=
      (hreach.trans (Sys.Reach.move hls)).trans (hchain' _ _ hch)
    cases b with
    | true =>
      subst hb
      refine ⟨(s.1, s.2.1, (s.2.2, true)), (l'.1, l'.2.1, (l'.2.2, true)),
        sfw_gate_move_true (M := M) (sem := sem) _ hls,
        sfw_gate_chain_true (M := M) (sem := sem) _ hch, θ', pre', gh', x', hR', ?_, hreach'⟩
      simp only
      rw [hbb]
      rfl
    | false =>
      subst hb
      rcases sfw_gate_keep_or hm rfl with hkeep | hokR
      · have hlz : KeepsInr (Dl, σl, ql).2.1 s.2.1 ∧
            Relation.ReflTransGen (fun a b => (sys M sem Lz).move a false b ∧
              KeepsInr a.2.1 b.2.1) s l' := by
          by_cases hout : σ'.out = σ.out
          · obtain ⟨h1, h2⟩ :=
              fwd_out_kept (hat _ _ _ _ _ _ hR) (hat _ _ _ _ _ _ hR') hls hch hout
            refine ⟨fun s₀ x₀ r₀ h => by rw [h1]; exact h, ?_⟩
            refine Sys.rtg_mono (fun a b h => ⟨h.1, fun s₀ x₀ r₀ h' => ?_⟩) h2
            rw [h.2]; exact h'
          · exact hcont E own G Rs F θ θ' pre pre' gh gh' x x' _ _ _ s l' acc
              (hat _ _ _ _ _ _ hR) (hat _ _ _ _ _ _ hR') hm' hθ hout hkeep hls hch
        refine ⟨(s.1, s.2.1, (s.2.2, false || acc)), (l'.1, l'.2.1, (l'.2.2, false || acc)),
          sfw_gate_move_keep (M := M) (sem := sem) _ false hls hlz.1,
          sfw_gate_chain_keep (M := M) (sem := sem) _ _ hlz.2, θ', pre', gh', x', hR', ?_,
          hreach'⟩
        simp only
        rw [hbb]
      · have hw := (hat _ _ _ _ _ _ hR).toFwdAtW
        obtain ⟨hG, hI⟩ := FwdAtW.proof_lzInv hFeq hw hokR
        have h1 := sfw_gate_move_ok (M := M) (sem := sem) okL false hls hI.1
        obtain ⟨hG', hI'⟩ := lz_move_inv hFeq hstuck hls hG hI
        obtain ⟨hc, -, -⟩ := lz_chain_gate hFeq hstuck (false || acc) hch hG' hI'
        refine ⟨_, _, h1, hc, θ', pre', gh', x', hR', ?_, hreach'⟩
        simp only
        rw [hbb]
  have hreach : ∀ v w v', Rel v w → Kp.Reach v v' →
      ∃ w', (sys M sem (Lz.gate okL)).Reach w w' ∧ Rel v' w' := by
    intro v w v' hR hr
    refine Sys.reach_of (fun v w v' hR ht => ?_) hR hr
    rcases ht with hs | ⟨acc, hm⟩
    · obtain ⟨w', hw', hR'⟩ := T1 v w v' hR hs
      exact ⟨w', Sys.Reach.step hw', hR'⟩
    · obtain ⟨w₁, w', hw₁, hw', hR'⟩ := T2 v w v' acc hR hm
      exact ⟨w', (Sys.Reach.move hw₁).trans (hchain _ _ hw'), hR'⟩
  have hR0 : Rel (r₀.1, r₀.2.1, (r₀.2.2, false)) (l₀.1, l₀.2.1, (l₀.2.2, false)) :=
    ⟨θ₀, pre₀, gh₀, x₀, h0, rfl, Sys.Reach.refl _⟩
  have hFQ : ∀ v w, Rel v w → goFQ F v → lzFQ F w := by
    rintro v w ⟨θ, pre, gh, x, hR, -, -⟩ hF
    exact FwdAtW.proof_lzFQ hFeq (hat _ _ _ _ _ _ hR).toFwdAtW hF w.2.2.2
  rcases hfut with ⟨v, h1, h2, h3⟩ | hi | ⟨v, h1, h2, h3⟩
  · obtain ⟨w, hw, hRw⟩ := hreach _ _ _ hR0 h1
    refine Or.inl ⟨w, hw, hFQ v w hRw h2, ?_⟩
    refine Sys.div_of (U := Kp) (R := Rel) (fun v w v' hR hs => T1 v w v' hR hs) ?_ hRw h3
    rintro v w ⟨θ, pre, gh, x, hR, -, -⟩ hb
    exact FwdAtW.proof_atBot (hat _ _ _ _ _ _ hR).toFwdAtW hb
  · refine Or.inr (Or.inl (Sys.inf_of_weak (R := Rel) hreach ?_ hR0 hi))
    intro v w v' hR hm
    obtain ⟨w₁, w', hw₁, hw', hR'⟩ := T2 v w v' true hR hm
    exact ⟨w, w₁, w', Sys.Reach.refl _, hw₁, hchain _ _ hw', hR'⟩
  · obtain ⟨w, hw, hRw⟩ := hreach _ _ _ hR0 h1
    refine Or.inr (Or.inr ⟨w, hw, hFQ v w hRw h2, ?_⟩)
    obtain ⟨θ, pre, gh, x, hR, -, -⟩ := hRw
    exact FwdAtW.proof_lzBQ (hat _ _ _ _ _ _ hR).toFwdAtW h3 w.2.2.2

end

end SSA.V7f394f5c.SC.Pool
