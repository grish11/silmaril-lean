module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrBaseA.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrOutVA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem fov_heap {σ : Cfg 𝔸 S W Fml X} {g₀ z₀ : Part 𝔸 W Fml} {i : Slot 𝔸}
    (hF : FitsAt sem σ g₀ z₀) (hi : i ∈ σ.slots) (hne : i ≠ Slot.env) :
    ∃ k : Part 𝔸 W Fml, Join g₀ (σ.part g₀ i) k := by
  obtain ⟨E, hE, hgE⟩ := hF.prod.take Cfg.env_mem_slots
  have hgE' : Join g₀ E z₀ := hgE
  obtain ⟨e, -, hje⟩ := hE.take (Finset.mem_erase.2 ⟨hne, hi⟩)
  obtain ⟨k, hk, -⟩ := join_assoc' hgE' hje
  exact ⟨k, hk⟩

theorem proof_fov_take {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' g₀ z₀ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hgv : l.given.Nonempty) (hnc : ∀ t x p o, l ≠ .cont t x p o)
    (hm : Move sem σ g l σ' g') (h2 : g₀.2 = g.2) (hF : FitsAt sem σ g₀ z₀) :
    ∃ gm : Part 𝔸 W Fml, Move sem σ g₀ l σ' gm ∧ gm.2 = g'.2 ∧ MvOk sem g₀ l gm ∧
      Fits sem σ' gm := by
  cases hm with
  | quiet _ => delta MvLbl.given at hgv; simp at hgv
  | cont _ _ _ => exact absurd rfl (hnc _ _ _ _)
  | node hact hnew =>
    rename_i lb T'
    have hpl : lb.plain := by
      cases lb <;> first
        | trivial
        | exact absurd hgv (by delta MvLbl.given; delta Lbl.given; simp)
    have ht := hact.tact_of_plain hpl
    suffices hs : ∃ gm : Part 𝔸 W Fml, TAct sem σ.toTbl g₀ lb T' gm ∧ gm.2 = g'.2 by
      obtain ⟨gm, ht', hgm⟩ := hs
      obtain ⟨zm, hzm⟩ := ht'.fitsAt_env hpl hF
      exact ⟨gm, .node (.node hpl ht') hnew, hgm, ⟨_, _, .node hpl ht'⟩, zm, hzm⟩
    have hgiv : lb.given.Nonempty := hgv
    cases ht with
    | fork _ _ _ _ => exact hpl.elim
    | stop _ _ _ _ _ _ => exact hpl.elim
    | detach _ _ _ _ _ _ _ => delta Lbl.given at hgiv; simp at hgiv
    | newlock _ _ _ _ _ _ _ _ => delta Lbl.given at hgiv; simp at hgiv
    | release _ _ _ _ _ _ _ _ _ => delta Lbl.given at hgiv; simp at hgiv
    | join a Q pq hj₀ ha hj' =>
      rename_i p₀
      obtain ⟨k, hk⟩ := fov_heap (i := Slot.ent a) hF
        (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha)) (by simp)
      rw [Cfg.part_ent_of ha] at hk
      refine ⟨(k.1, g'.2), .join a Q pq (p₀ := (g₀.1, p₀.2)) ⟨join_emp g₀.1, ?_⟩ ha ⟨hk.1, hj'.2⟩,
        rfl⟩
      rw [h2]; exact hj₀.2
    | destroy ℓ R r hj₀ hl₀ hj' =>
      rename_i p₀
      obtain ⟨k, hk⟩ := fov_heap (i := Slot.lock ℓ) hF
        (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl₀)) (by simp)
      rw [Cfg.part_lock_of hl₀] at hk
      refine ⟨(k.1, g'.2), .destroy ℓ R r (p₀ := (g₀.1, p₀.2)) ⟨join_emp g₀.1, ?_⟩ hl₀
        ⟨hk.1, hj'.2⟩, rfl⟩
      rw [h2]; exact hj₀.2
    | acquire ℓ cl r hh hj₀ hl₀ hj₁ hj' =>
      rename_i p₀ p₁
      obtain ⟨k, hk⟩ := fov_heap (i := Slot.lock ℓ) hF
        (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl₀)) (by simp)
      rw [Cfg.part_lock_of hl₀] at hk
      refine ⟨(k.1, g'.2), .acquire ℓ cl r (p₀ := (g₀.1, p₀.2)) (p₁ := (g₀.1, p₁.2)) hh
        ⟨join_emp g₀.1, ?_⟩ hl₀ ⟨join_emp g₀.1, hj₁.2⟩ ⟨hk.1, hj'.2⟩, rfl⟩
      rw [h2]; exact hj₀.2

theorem LzBd.proof_fov_given {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) : l.given.Nonempty := by
  induction h with
  | one _ hu _ _ => exact ⟨_, hu⟩
  | more _ _ hu _ _ => exact ⟨_, hu⟩

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem FwdAtW.proof_mono_names {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r (D, σ, q)) (hD : D ⊆ D')
    (hρ : r.2.2.1.pool ≠ FMap.empty) :
    FwdAtW M sem E own G Rs F τz d θ pre gh x r (D', σ, q) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h.names
  refine { h with
    names := ⟨s, h1, h2, h3, fun a ha => hD (h4 a ha)⟩
    phase := ?_
    knownL := h.knownL.mono hD }
  rcases h.phase with ⟨h0, -⟩ | ⟨ha, hb, hI⟩
  · exact absurd h0 hρ
  · exact Or.inr ⟨ha, hb, { hI with pcD := hI.pcD.trans hD }⟩

end

end SSA.V76b54c82.SC.Pool
