module

public import Silmaril.Proofs.SSA.PowersetFlowcharts.Sim

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison
open Silmaril.Relational.UB

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {L M E N : S.LTy} {Γ : Ctx S} {P : S.CTy} {γ : C.Env Γ} {x : C.Arg P}

/-- The first effectful call faults in the probe, or pure control
reduces to a single normal point whatever the actions do. -/
def Classified (F : Set S.EOp) (t : LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) : Prop :=
  read C (probe C F) t γ x = ⊤ ∨
    ∃ o, (∀ a, read C a t γ x = quiet o) ∧ Routes t γ x o

variable {F : Set S.EOp}

omit [SepAlg H] in
theorem top_seq {X Y : Type} (k : X → Beh H Y) : seq (⊤ : Beh H X) k = ⊤ := by
  funext w
  rfl

theorem read_step {p q : C.Point L} (e : Spec.Step p q) (a : Actions C) :
    read C a p.t p.γ p.x = read C a q.t q.γ q.x :=
  congrArg Prod.fst (Spec.step_eval (PowersetComparison.step a e))

theorem follows {t : LTm S Γ L P} {D : Ctx S} {R : S.CTy} {s : LTm S D L R}
    {δ : C.Env D} {y : C.Arg R}
    (e : ∀ a, read C a t γ x = read C a s δ y)
    (red : ∀ o, Routes s δ y o → Routes t γ x o)
    (h : Classified F s δ y) : Classified F t γ x :=
  h.imp (fun f => (e _).trans f)
    (fun ⟨o, r, u⟩ => ⟨o, fun a => (e a).trans (r a), red o u⟩)

theorem classify_slet {s : Lbl S Γ L M} {t : LTm S Γ M P}
    (hs : ∀ y, Classified F s γ y) (ht : Classified F t γ x) :
    Classified F (.slet s t) γ x := by
  have run (a : Actions C) : read C a (.slet s t) γ x =
      seq (read C a t γ x) (read C a s γ) := congrArg Prod.fst (Spec.eval_slet s t)
  have red {N : S.LTy} (k : Lbl S Γ N L) : Red (C := C)
      ⟨(LTm.slet s t).ssubst k, γ, x⟩ ⟨t.ssubst (s.ssubst k), γ, x⟩ :=
    ofStep (.plain (.slet_beta _ _))
  rcases ht with f | ⟨_ | y, e, d⟩
  · exact Or.inl (by rw [run, f, top_seq])
  · exact Or.inr ⟨none, fun a => by rw [run, e, quiet, bot_seq]; rfl,
      fun k => (red k).trans (d (s.ssubst k))⟩
  · exact follows (fun a => by rw [run, e, quiet, ret_seq])
      (fun _ h _ k => (red k).trans ((d (s.ssubst k)).trans (h k))) (hs y)

variable {s : Lbl S Γ L E} {t : Lbl S Γ (.prod E M) M}

private theorem read_fix (a : Actions C) (y : C.Exit M) :
    read C a (.fix s t) γ y = seq (dagger (read C a t γ) y) (read C a s γ) :=
  congrArg Prod.fst (Spec.eval_fix (C := replace C a) (γ := env a γ) s t y)

private theorem fix_red (y : C.Exit M) (k : Lbl S Γ N L) : Red (C := C)
    ⟨(LTm.fix s t).ssubst k, γ, y⟩ ⟨t.ssubst (.pair (s.ssubst k) (.fix (s.ssubst k) t)), γ, y⟩ :=
  ofStep (.plain (.fix_beta _ _))

/-- Every state not yet classified must take a silent back edge to
another such state. Least iteration and the simulation rule settle
this remaining case, even for infinitely many loop states. -/
theorem classify_fix (hs : ∀ y, Classified F s γ y)
    (ht : ∀ y, Classified F t γ y) (x : C.Exit M) : Classified F (.fix s t) γ x := by
  let D := fun y => ¬ Classified F (.fix s t) γ y
  have closed : ∀ y, D y → ∃ z, D z ∧ Routes t γ y (some (Sum.inr z)) ∧
      ∀ a, read C a t γ y = ret (Sum.inr z) := by
    intro y hy
    rcases ht y with f | ⟨_ | (z | z), e, d⟩
    · exact (hy (Or.inl (by rw [read_fix, dagger_fix, f, top_seq, top_seq]))).elim
    · apply False.elim
      apply hy
      refine Or.inr ⟨none, fun a => ?_, fun k => (fix_red y k).trans (d _)⟩
      rw [read_fix, dagger_fix, e, quiet, bot_seq, bot_seq]
      rfl
    · apply False.elim
      apply hy
      refine follows ?_ ?_ (hs z)
      · intro a
        rw [read_fix, dagger_fix, e, quiet, ret_seq, Sum.elim_inl, ret_seq]
      · intro o r _ k
        exact (fix_red y k).trans ((d _).trans ((ofStep (.left _ _)).trans (r k)))
    · refine ⟨z, fun h => hy (follows ?_ ?_ h), d, e⟩
      · intro a
        rw [read_fix, dagger_fix, e, quiet, ret_seq, Sum.elim_inr, read_fix]
      · intro o r _ k
        exact (fix_red y k).trans ((d _).trans ((ofStep (.right _ _)).trans (r k)))
  by_contra hx
  apply hx
  refine Or.inr ⟨none, fun a => ?_, fun k => ?_⟩
  · have finite : ∀ n y, D y → approx (read C a t γ) n y = ⊥ := by
      intro n
      induction n with
      | zero => exact fun _ _ => rfl
      | succ n ih =>
        intro y hy
        obtain ⟨z, hz, _, e⟩ := closed y hy
        simp only [approx, e a, ret_seq, Sum.elim_inr, ih z hz]
    have e : dagger (read C a t γ) x = ⊥ := by
      funext w
      simp only [dagger, finite _ _ hx, Pi.bot_apply, iSup_bot]
    rw [read_fix, e, bot_seq]
    rfl
  · apply silent_loop D _ hx
    intro y hy
    obtain ⟨z, hz, d, _⟩ := closed y hy
    exact ⟨z, hz, d⟩

theorem classify (C : Spec H S) (t : LTm S Γ L P) (ht : Spec.uses t ⊆ F)
    (γ : C.Env Γ) (x : C.Arg P) : Classified F t γ x := by
  induction t with
  | stoup => exact .inr ⟨some x, fun _ => rfl, fun _ => Red.refl _⟩
  | top => exact x.elim
  | abort v => exact (C.interp.interpP v γ).elim
  | fst t ih =>
    exact follows (read_step (.fst t)) (fun _ h _ k => (ofStep (.fst _)).trans (h k))
      (ih ht γ (.inl x))
  | snd t ih =>
    exact follows (read_step (.snd t)) (fun _ h _ k => (ofStep (.snd _)).trans (h k))
      (ih ht γ (.inr x))
  | pair t s it is' =>
    cases x with
    | inl y =>
      exact follows (read_step (.left t s)) (fun _ h _ k => (ofStep (.left _ _)).trans (h k))
        (it (Set.Subset.trans Set.subset_union_left ht) γ y)
    | inr y =>
      exact follows (read_step (.right t s)) (fun _ h _ k => (ofStep (.right _ _)).trans (h k))
        (is' (Set.Subset.trans Set.subset_union_right ht) γ y)
  | app t v ih =>
    exact follows (read_step (.app t v)) (fun _ h _ k => (ofStep (.app _ v)).trans (h k))
      (ih ht γ (C.interp.interpP v γ))
  | lam t ih =>
    exact follows (read_step (.lam t))
      (fun o h _ k => (ofStep (.lam _)).trans ((h k.wk).trans (target_wk k o x)))
      (ih ht (γ, x) .unit)
  | let_ v t ih =>
    exact follows (read_step (.let_ v t))
      (fun o h _ k => (ofStep (.let_ v _)).trans ((h k.wk).trans (target_wk k o _)))
      (ih ht (γ, _) .unit)
  | letpair v t ih =>
    exact follows (read_step (.letpair v t))
      (fun o h _ k => (ofStep (.letpair v _)).trans
        ((h k.wk.wk).trans ((target_wk k.wk o _).trans (target_wk k o _))))
      (ih ht ((γ, _), _) .unit)
  | case v t s it is' =>
    cases e : C.interp.interpP v γ with
    | inl y =>
      exact follows (read_step (.caseL v t s e))
        (fun o h _ k => (ofStep (.caseL v _ _ e)).trans ((h k.wk).trans (target_wk k o y)))
        (it (Set.Subset.trans Set.subset_union_left ht) (γ, y) .unit)
    | inr y =>
      exact follows (read_step (.caseR v t s e))
        (fun o h _ k => (ofStep (.caseR v _ _ e)).trans ((h k.wk).trans (target_wk k o y)))
        (is' (Set.Subset.trans Set.subset_union_right ht) (γ, y) .unit)
  | op f v r _ =>
    left
    have hf : f ∈ F := ht (Set.mem_insert _ _)
    let a := probe C F
    change seq (a f ((replace C a).interp.interpP v (env a γ)))
      (fun y => (replace C a).run r (env a γ, y) .unit) = ⊤
    have e : a f = fun _ => ⊤ := by simp [a, probe, hf]
    simp only [e, top_seq]
  | slet s t hs ht' =>
    exact classify_slet (hs (Set.Subset.trans Set.subset_union_left ht) γ)
      (ht' (Set.Subset.trans Set.subset_union_right ht) γ x)
  | fix s t hs ht' =>
    exact classify_fix (hs (Set.Subset.trans Set.subset_union_left ht) γ)
      (ht' (Set.Subset.trans Set.subset_union_right ht) γ) x

end Silmaril.SSA.PowersetFlowcharts.Proofs
