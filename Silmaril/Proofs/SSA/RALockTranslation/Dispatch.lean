module

public import Silmaril.SSA.RALockTranslation.Dispatch.Defs

/-! Exact memory and ownership-transfer steps in Neel Krishnaswami's
named lock machine, §§8.7, 9.4(d). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  (g : Registry A L El) {w : WStore A (Val A)} {F : Finset L} {B : Finset A}

omit [DecidableEq L] in
private theorem acq_inj : Function.Injective g.acq := by
  intro i j h
  obtain ⟨hs, he⟩ := ActSig.Act.mk.inj h
  exact g.inj (Sigma.ext (Sum.inr.inj hs) he)

omit [DecidableEq L] in
private theorem rel_inj : Function.Injective g.rel := by
  intro i j h
  obtain ⟨hs, he⟩ := ActSig.Act.mk.inj h
  exact g.inj (Sigma.ext (GKind.exhale.inj (Sum.inr.inj (Sum.inl.inj hs))) he)

omit [DecidableEq L] in
private theorem disjoint_ops (i j : L) : g.acq i ≠ g.rel j := by
  intro h
  cases (ActSig.Act.mk.inj h).1

theorem dispatch (i : L) :
    g.locks.op (g.acq i) = some (.acq i) ∧ g.locks.op (g.rel i) = some (.rel i) := by
  exact ⟨(famOp_acq (acq_inj g)).mpr rfl, (famOp_rel (rel_inj g) (disjoint_ops g)).mpr rfl⟩

theorem ordinary (a : (raSig A (Val A)).Act) :
    g.locks.op (baseAct A _ El a) = none := by
  apply famOp_none.mpr
  constructor <;> intro i h <;> cases (ActSig.Act.mk.inj h).1

/-- Take blocks on a held lock. An actual acquisition leaves all cells in place. -/
theorem take_step (i : L) (b : El (g.sort i)) (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (takeOp (g.family i)) (w, Free.some F) B (Tree.ret b) z ↔
    i ∈ F ∧ b = g.index i ∧ z = (w, Free.some (F.erase i)) ∧ B = ∅ := by
  have hop := (dispatch g i).1
  have ok (v : El (g.sort i)) : g.locks.ok (g.acq i) v ↔ v = g.index i :=
    famOk_acq (acq_inj g) (disjoint_ops g)
  constructor
  · intro h
    obtain ⟨_, hn⟩ := h.stepN
    have hc := StepN.lock_cases (a := g.acq i) hn
    rw [hop] at hc
    rcases hc with ⟨j, v, e, hi, hv, hb, hz, he⟩ | ⟨j, _, e, _⟩ | ⟨e, _⟩
    · cases e
      exact ⟨hi, (Tree.ret_inj hb).trans ((ok v).mp hv), hz, he⟩
    · cases e
    · cases e
  · rintro ⟨hi, rfl, rfl, rfl⟩
    apply Step.node_empty (a := g.acq i) (Tree.supports_op (supp_supports _))
    · change lockStep _ _ _ (g.locks.op (g.acq i)) = _
      rw [hop]
      rfl
    · exact ⟨_, F, rfl, hi, (ok _).mpr rfl, rfl⟩

/-- Registered release has no owner test. It only inserts the free bit. -/
theorem give_step (i : L) (b : El (g.sort i)) (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (exhaleOp (g.family i)) (w, Free.some F) B (Tree.ret b) z ↔
    b = g.index i ∧ z = (w, Free.some (insert i F)) ∧ B = ∅ := by
  have hop := (dispatch g i).2
  have ok (v : El (g.sort i)) : g.locks.ok (g.rel i) v ↔ v = g.index i :=
    famOk_rel (rel_inj g) (disjoint_ops g)
  constructor
  · intro h
    obtain ⟨_, hn⟩ := h.stepN
    have hc := StepN.lock_cases (a := g.rel i) hn
    rw [hop] at hc
    rcases hc with ⟨j, _, e, _⟩ | ⟨j, v, e, hv, hb, hz, he⟩ | ⟨e, _⟩
    · cases e
    · cases e
      exact ⟨(Tree.ret_inj hb).trans ((ok v).mp hv), hz, he⟩
    · cases e
  · rintro ⟨rfl, rfl, rfl⟩
    apply Step.node_empty (a := g.rel i) (Tree.supports_op (supp_supports _))
    · change lockStep _ _ _ (g.locks.op (g.rel i)) = _
      rw [hop]
      rfl
    · exact ⟨_, F, rfl, (ok _).mpr rfl, rfl⟩

/-- In the global machine the memory step is precisely the original
well-formed RA step, including its binder and exact reply. -/
theorem memory_step (a : (raSig A (Val A)).Act) (b : (raSig A (Val A)).Ret a.kind)
    (z : WStore A (Val A) × Free L) :
    (lockMachine g.locks).Step (memOp El a) (w, Free.some F) B (Tree.ret b) z ↔
    z.2 = Free.some F ∧ (raW A (Val A)).Step (Tree.op a) w B (Tree.ret b) z.1 := by
  let m := baseAct A (WStore A (Val A)) El a
  have hop := ordinary g a
  constructor
  · intro h
    obtain ⟨_, hn⟩ := h.stepN
    have hc := StepN.lock_cases (a := baseAct A _ El a) hn
    rw [hop] at hc
    rcases hc with ⟨_, _, e, _⟩ | ⟨_, _, e, _⟩ | ⟨_, u, rfl, st⟩
    · cases e
    · cases e
    obtain ⟨O, v, ho, hm, hb, ⟨s, hs, hd⟩, hw, he⟩ := st.step.node_inv
    have ha : Supports (↑s : Set A) a := by
      intro π hp
      exact congrArg (fun arg => (⟨a.kind, arg⟩ : (raSig A (Val A)).Act))
        (eq_of_heq (ActSig.Act.mk.inj (Tree.supports_node_act hs π hp)).2)
    obtain rfl := Tree.ret_inj he
    exact ⟨rfl, a, _, O, _, rfl, ho, hm, hb, ⟨s, Tree.supports_op ha, hd⟩, hw, rfl⟩
  · obtain ⟨u, f⟩ := z
    rintro ⟨rfl, st⟩
    obtain ⟨O, v, ho, hm, hb, ⟨s, hs, hd⟩, hw, he⟩ := st.node_inv
    obtain rfl := Tree.ret_inj he
    have ha : Supports (↑s : Set A) m := fun π hp =>
      congrArg (baseAct A _ El) (Tree.supports_node_act hs π hp)
    have heO : (raLockM A (Val A) El).step m w = some O := ho
    refine ⟨m, _, {o | ∃ D v z, Res.mk D (v, z) ∈ O ∧ o = Res.mk D (v, (z, Free.some F))}, _, rfl, ?_, ?_, ?_, ⟨s, Tree.supports_op ha, hd⟩, ?_, rfl⟩
    · change lockStep _ _ _ (g.locks.op (baseAct A _ El a)) = _
      rw [hop, lockStep, heO]
      rfl
    · exact ⟨B, _, _, hm, rfl⟩
    · change B ⊆ supp (𝔸 := A) (b, u, Free.some F)
      simpa only [supp_prod, supp_free, Finset.union_empty] using hb
    · simpa only [supp_prod, supp_free, Finset.union_empty] using hw

end SSA.RALockTranslation.Proofs
