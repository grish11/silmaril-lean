module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.Sys

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys
open _root_.SSA.Sys (Inf.into_of Inf.of_reach Reach Reach.refl)

section

variable {St : Type*} {S : Sys St} {FQ BQ P : St → Prop}

theorem Fut.proof_of_reach {u u' : St} (hr : S.Reach u u') (h : (Sys.Fut S) FQ BQ u') : (Sys.Fut S) FQ BQ u := by
  rcases h with ⟨w, h1, h2, h3⟩ | h | ⟨w, h1, h2, h3⟩
  · exact Or.inl ⟨w, hr.trans h1, h2, h3⟩
  · exact Or.inr (Or.inl (Inf.of_reach hr h))
  · exact Or.inr (Or.inr ⟨w, hr.trans h1, h2, h3⟩)

theorem proof_fut_false_iff {u : St} : (Sys.Fut S) (fun _ => False) BQ u ↔ S.Inf u := by
  constructor
  · rintro (⟨w, -, h, -⟩ | h | ⟨w, -, h, -⟩)
    · exact h.elim
    · exact h
    · exact h.elim
  · exact fun h => Or.inr (Or.inl h)

theorem Fut.proof_mono {FQ' BQ' : St → Prop} (hF : ∀ w, FQ w → FQ' w) (hB : ∀ w, FQ w → BQ w → BQ' w)
    {u : St} (h : (Sys.Fut S) FQ BQ u) : (Sys.Fut S) FQ' BQ' u := by
  rcases h with ⟨w, h1, h2, h3⟩ | h | ⟨w, h1, h2, h3⟩
  · exact Or.inl ⟨w, h1, hF w h2, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨w, h1, hF w h2, hB w h2 h3⟩)

theorem Fut.proof_of_into {u : St} (h : (Sys.Fut (S.into P)) FQ BQ u) : (Sys.Fut S) FQ BQ u := by
  rcases h with ⟨w, h1, h2, h3⟩ | h | ⟨w, h1, h2, h3⟩
  · exact Or.inl ⟨w, h1.of_into, h2, h3.of_into⟩
  · exact Or.inr (Or.inl h.of_into)
  · exact Or.inr (Or.inr ⟨w, h1.of_into, h2, h3⟩)

theorem Reach.proof_into_of_aux {u a w : St} (hr : S.Reach a w)
    (hP : ∀ v, S.Reach a v → S.Reach v w → v = u ∨ P v) :
    (S.into P).Reach a w ∨ (S.into P).Reach u w := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl (Reach.refl _)
  | @head a x ht hxw ih =>
    have ih' := ih (fun v hv hvw => hP v (Relation.ReflTransGen.head ht hv) hvw)
    rcases ih' with ih' | ih'
    · rcases hP x (Relation.ReflTransGen.single ht) hxw with rfl | hPx
      · exact Or.inr ih'
      · refine Or.inl (Relation.ReflTransGen.head ?_ ih')
        rcases ht with hs | ⟨b, hm⟩
        · exact Or.inl ⟨hs, hPx⟩
        · exact Or.inr ⟨b, hm, hPx⟩
    · exact Or.inr ih'

theorem Reach.proof_into_of {u w : St} (hr : S.Reach u w)
    (hP : ∀ v, S.Reach u v → S.Reach v w → v = u ∨ P v) : (S.into P).Reach u w :=
  (Reach.proof_into_of_aux hr hP).elim id id

theorem Fut.proof_into_or (hFQ : ∀ w w', FQ w → S.step w w' → FQ w') {u : St} (h : (Sys.Fut S) FQ BQ u) :
    (∃ u₁, S.Reach u u₁ ∧ ¬ P u₁ ∧ (Sys.Fut S) FQ BQ u₁) ∨ (Sys.Fut (S.into P)) FQ BQ u := by
  by_cases hex : ∃ u₁, S.Reach u u₁ ∧ ¬ P u₁ ∧ (Sys.Fut S) FQ BQ u₁
  · exact Or.inl hex
  right
  have hno : ∀ u₁, S.Reach u u₁ → (Sys.Fut S) FQ BQ u₁ → P u₁ := fun u₁ hr hf =>
    by_contra fun hP => hex ⟨u₁, hr, hP, hf⟩
  rcases h with ⟨w, hr, hFw, hd⟩ | hi | ⟨w, hr, hFw, hBw⟩
  · refine Or.inl ⟨w, Reach.proof_into_of hr fun v hv hvw => Or.inr (hno v hv
      (Fut.proof_of_reach hvw (Or.inl ⟨w, Reach.refl _, hFw, hd⟩))), hFw, ?_⟩
    have hFQ' : ∀ x, S.SReach w x → FQ x := by
      intro x hx
      induction hx with
      | refl => exact hFw
      | tail _ hs ih => exact hFQ _ _ ih hs
    refine ⟨fun x => S.SReach w x ∧ S.Div x, ⟨Relation.ReflTransGen.refl, hd⟩, ?_⟩
    rintro x ⟨hx, hdx⟩
    rcases hdx.unfold with hb | ⟨x', hs, hd'⟩
    · exact Or.inl hb
    · have hx' : S.SReach w x' := hx.tail hs
      have hPx' : P x' := hno x' (hr.trans hx'.reach)
        (Or.inl ⟨x', Reach.refl _, hFQ' x' hx', hd'⟩)
      exact Or.inr ⟨x', ⟨hs, hPx'⟩, hx', hd'⟩
  · exact Or.inr (Or.inl (Inf.into_of (fun v hv hiv => hno v hv (Or.inr (Or.inl hiv))) hi))
  · exact Or.inr (Or.inr ⟨w, Reach.proof_into_of hr fun v hv hvw => Or.inr (hno v hv
      (Fut.proof_of_reach hvw (Or.inr (Or.inr ⟨w, Reach.refl _, hFw, hBw⟩)))), hFw, hBw⟩)

end

end SSA.V76b54c82.Sys

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V6807f849 (Sys.live_inf_seq)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_atBot libJoinF_div libJoinF_live_inf libJoinF_reach)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem ShowsLeS.proof_fut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {X : Type u} [Nominal 𝔸 X] {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {s : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : ShowsLeS M sem Sp s c c' p) {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : s ⊆ D)
    (hK : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) (FQ BQ : E.Q → Prop)
    (hf : (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2) (D, Cfg.one T t c p o, q)) :
    (Sys.Fut (sys M sem E)) (fun w => FQ w.2.2) (fun w => BQ w.2.2) (D, Cfg.one T t c' p o, q) := by
  rcases hf with ⟨⟨D', σ', q'⟩, h1, h2, h3⟩ | hi | ⟨⟨D', σ', q'⟩, h1, h2, h3⟩
  · obtain ⟨D'', σ'', hr, hd⟩ := h.divAt E D q t T o hD hK hSp hF q' ⟨D', σ', h1, h3⟩
    exact Or.inl ⟨(D'', σ'', q'), hr, h2, hd⟩
  · exact Or.inr (Or.inl (h.infs E D q t T o hD hK hSp hF hi))
  · obtain ⟨D'', σ'', hr⟩ := h.covers E D q t T o hD hK hSp hF q' ⟨D', σ', h1⟩
    exact Or.inr (Or.inr ⟨(D'', σ'', q'), hr, h2, h3⟩)

theorem proof_fut_of_gate {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
    {Y₁ A₁ : Type u} [Nominal 𝔸 Y₁] [Nominal 𝔸 A₁]
    {E₀ : SSA.Pool.Env 𝔸 W Fml (Y₁ ⊕ A₁)} (ok : E₀.Q → Prop)
    {FQ BQ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y₁ ⊕ A₁) × E₀.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml (Y₁ ⊕ A₁) × (E₀.gate ok).Q}
    (h : (Sys.Fut (sys M sem (E₀.gate ok))) (fun w => FQ (w.1, w.2.1, w.2.2.1))
      (fun w => BQ (w.1, w.2.1, w.2.2.1)) u) :
    (Sys.Fut (sys M sem E₀)) FQ BQ (u.1, u.2.1, u.2.2.1) := by
  rcases h with ⟨w, h1, h2, h3⟩ | h | ⟨w, h1, h2, h3⟩
  · obtain ⟨_, hr, rfl⟩ := (gate_sim (M := M) (sem := sem) ok).reach rfl h1
    exact Or.inl ⟨_, hr, h2, (gate_sim (M := M) (sem := sem) ok).div rfl h3⟩
  · exact Or.inr (Or.inl ((gate_sim (M := M) (sem := sem) ok).inf rfl h))
  · obtain ⟨_, hr, rfl⟩ := (gate_sim (M := M) (sem := sem) ok).reach rfl h1
    exact Or.inr (Or.inr ⟨_, hr, h2, h3⟩)

theorem proof_lazyGateF_false {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u} {A' : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
    (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') :
    lazyGateF M sem E G (fun _ => False) J c τ = lazyGate M sem E G J c τ :=
  rfl

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {G : Finset 𝔸}

theorem proof_bsEnv_move {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {a a' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (h : BsEnv sem E a B N l acc a') :
    ∃ B' N' l' q', E.move a.2.2 B' N' l' acc q' := by
  cases h with
  | env hm _ _ _ => exact ⟨_, _, _, _, hm⟩
  | take hm _ _ _ _ => exact ⟨_, _, _, _, hm⟩

theorem proof_lib_keep_F (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).tr v v') (hF : F v.2.2.env) : F v'.2.2.env := by
  rcases h with hs | ⟨b, hm⟩
  · cases hs
    exact hF
  · cases hm with
    | mk _ hmv _ _ _ =>
      rcases hmv with ⟨hl, -⟩ | ⟨hb, -, -⟩
      · cases hl <;> exact hF
      · obtain ⟨B', N', l', q', hE⟩ := proof_bsEnv_move hb
        exact (hstuck _ hF _ _ _ _ _ hE).elim

theorem proof_lib_move_true (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q} {b : Bool}
    (h : (sys M sem (Env.liberal M sem E F)).move v b v') (hF : F v.2.2.env) :
    (sys M sem (Env.liberal M sem E F)).move v true v' := by
  cases h with
  | mk hz hmv hMv hFt hdj =>
    rcases hmv with ⟨hl, -⟩ | ⟨hb, -, -⟩
    · exact EMove.mk hz (Or.inl ⟨hl, fun _ => hF⟩) hMv hFt hdj
    · obtain ⟨B', N', l', q', hE⟩ := proof_bsEnv_move hb
      exact (hstuck _ hF _ _ _ _ _ hE).elim

theorem proof_lib_marked_F (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).move v true v') : F v.2.2.env := by
  cases h with
  | mk _ hmv _ _ _ =>
    rcases hmv with ⟨-, hacc⟩ | ⟨hb, -, -⟩
    · exact hacc rfl
    · obtain ⟨B', N', l', q', hE⟩ := proof_bsEnv_move hb
      exact (hmk _ _ _ _ _ hE).elim

theorem proof_div_of_live_stuck {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop}
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hF : F u.2.2) (h : (SSA.V6807f849.Sys.live (sys M sem E)).Inf u) :
    (sys M sem E).Div u := by
  obtain ⟨f, h0, htr, -⟩ := Sys.live_inf_seq h
  have hnm : ∀ (s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (b : Bool), F s.2.2 →
      ¬ (sys M sem E).move s b s' := by
    intro s s' b hFs hm
    have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l b q') s s' := hm
    cases hm' with
    | mk _ hmE _ _ _ => exact hstuck _ hFs _ _ _ _ _ hmE
  have hall : ∀ i, F (f i).2.2 ∧ (sys M sem E).step (f i) (f (i + 1)) := by
    intro i
    have hFi : F (f i).2.2 := by
      induction i with
      | zero => exact h0 ▸ hF
      | succ i ih =>
        exact (sreach_of_stuck hstuck (Relation.ReflTransGen.single (htr i)) ih).2
    refine ⟨hFi, ?_⟩
    rcases htr i with hs | ⟨b, hm⟩
    · exact hs
    · exact (hnm _ _ b hFi hm).elim
  refine ⟨fun x => ∃ i, x = f i, ⟨0, h0.symm⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact Or.inr ⟨f (i + 1), (hall i).2, i + 1, rfl⟩

theorem proof_lib_reach_F (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : (sys M sem (Env.liberal M sem E F)).Reach v v') (hF : F v.2.2.env) : F v'.2.2.env := by
  induction h with
  | refl => exact hF
  | tail _ ht ih => exact proof_lib_keep_F hstuck ht ih

theorem proof_libDiv_fut (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    (h : ∃ v, (sys M sem (Env.liberal M sem E F)).Reach u v ∧ F v.2.2.env ∧ LibFut M sem E F v) :
    (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ u := by
  obtain ⟨v, hr, hFv, hL | ⟨v', hr', hb⟩⟩ := h
  · obtain ⟨f, h0, htr, -⟩ := Sys.live_inf_seq hL
    have hFf : ∀ i, F (f i).2.2.env := by
      intro i
      induction i with
      | zero => exact h0 ▸ hFv
      | succ i ih => exact proof_lib_keep_F hstuck (htr i) ih
    have hRf : ∀ i, (sys M sem (Env.liberal M sem E F)).Reach v (f i) := by
      intro i
      induction i with
      | zero => exact h0 ▸ Sys.Reach.refl _
      | succ i ih => exact ih.tail (htr i)
    by_cases hall : ∃ N, ∀ j, N ≤ j → (sys M sem (Env.liberal M sem E F)).step (f j) (f (j + 1))
    · obtain ⟨N, hN⟩ := hall
      refine Or.inl ⟨f N, hr.trans (hRf N), hFf N, ?_⟩
      refine ⟨fun x => ∃ j, N ≤ j ∧ x = f j, ⟨N, le_rfl, rfl⟩, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact Or.inr ⟨f (j + 1), hN j hj, j + 1, by omega, rfl⟩
    · push Not at hall
      have hm : ∀ i, ∃ j, i ≤ j ∧ (sys M sem (Env.liberal M sem E F)).move (f j) true (f (j + 1)) := by
        intro i
        obtain ⟨j, hij, hns⟩ := hall i
        rcases htr j with hs | ⟨b, hmv⟩
        · exact (hns hs).elim
        · exact ⟨j, hij, proof_lib_move_true hstuck hmv (hFf j)⟩
      have hi := Sys.Inf.of_seq htr hm 0
      rw [h0] at hi
      exact Or.inr (Or.inl (Sys.Inf.of_reach hr hi))
  · have hFv' : F v'.2.2.env := proof_lib_reach_F hstuck hr' hFv
    rcases hb with hb | hb
    · exact Or.inl ⟨v', hr.trans hr', hFv', Sys.Div.of_bot hb⟩
    · exact Or.inr (Or.inr ⟨v', hr.trans hr', hFv', hb⟩)

theorem proof_libJoinF_fut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q') {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m : Cfg 𝔸 S W Fml Y}
    (h : LibJoinF M sem E G π v u m)
    (hf : (Sys.Fut (sys M sem (Env.liberal M sem E F))) (libFQ F) libBQ v) : DivF M sem E F u := by
  have hFu : ∀ {π' : FinPerm 𝔸} {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {m' : Cfg 𝔸 S W Fml Y},
      LibJoinF M sem E G π' v' u' m' → F v'.2.2.env → F u'.2.2 := by
    intro π' v' u' m' hj hF
    rw [hj.base.base.env]
    exact hFeq π' hj.base.base.fixG _ hF
  rcases hf with ⟨w, hr, hFw, hd⟩ | hi | ⟨w, hr, hFw, hb⟩
  · obtain ⟨π', u', m', hu, hJ⟩ := libJoinF_reach hW hE hI hM hL hsem hTok hN F h hr
    exact ⟨u', hu, hFu hJ hFw, libJoinF_div hW hE hI hM hL hsem hTok hN F hJ hd⟩
  · obtain ⟨v₁, v₂, hr, hm, hi₂⟩ := hi.unfold
    have hFv₁ : F v₁.2.2.env := proof_lib_marked_F hmk hm
    obtain ⟨π', u₁, m', hu, hJ⟩ := libJoinF_reach hW hE hI hM hL hsem hTok hN F h hr
    have hFu₁ : F u₁.2.2 := hFu hJ hFv₁
    have hli : (SSA.V6807f849.Sys.live (sys M sem E)).Inf u₁ :=
      libJoinF_live_inf hW hE hI hM hL hsem hTok hN F hJ (SSA.V6807f849.Sys.Inf.live (Sys.Inf.of_move hm hi₂))
    exact ⟨u₁, hu, hFu₁, proof_div_of_live_stuck hstuck hFu₁ hli⟩
  · obtain ⟨π', u', m', hu, hJ⟩ := libJoinF_reach hW hE hI hM hL hsem hTok hN F h hr
    exact ⟨u', hu, hFu hJ hFw, Sys.Div.of_bot (libJoinF_atBot hJ (Or.inr hb))⟩

end

end SSA.V76b54c82.SC.Pool
