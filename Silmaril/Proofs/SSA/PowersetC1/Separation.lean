module

public import Silmaril.SSA.PowersetC1.Defs
import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! The test by spare resources uses PowersetComparison's invariance
theorem for Neel Krishnaswami's powerset control rules. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison Silmaril.Relational.UB
universe u

theorem triple_inter {H X : Type u} [SepAlg H] {U : Set H} {k : Beh H X} {P Q : Post H X}
    (p : Triple U k P) (q : Triple U k Q) : Triple U k (fun x => P x ∩ Q x) := by
  intro h hh g w j
  obtain ⟨safe, hp⟩ := (Catastrophic.wp_iff _).mp (p hh g w j)
  obtain ⟨_, hq⟩ := (Catastrophic.wp_iff _).mp (q hh g w j)
  refine (Catastrophic.wp_iff _).mpr ⟨safe, fun z hz => ?_⟩
  obtain ⟨s, ps, js⟩ := hp z hz
  obtain ⟨t, qt, jt⟩ := hq z hz
  exact ⟨s, ⟨ps, join_cancel jt js ▸ qt⟩, js⟩

variable (D : Data) [DecidableEq D.Loc] (c : Call D)

theorem valid_left : (spec D (fun _ => ret (.inl ()))).Valid := by
  rintro (_ | f) a e
  · cases e with
    | inl x => exact triple_ret ((probe D a).post (.inl x)) (.inl ())
    | inr x => exact triple_ret ((probe D a).post (.inr x)) (.inl ())
  · exact valid D f a e

private theorem typed_jump (v : Tm (sig D) .pure [bitTy D, argTy D] (bitTy D)) :
    (spec D c).Typed (.op none (.var .z) (.app .stoup v) : Reg (sig D) [argTy D] (.arr (bitTy D)))
      (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  rintro γ ⟨⟩
  have k : ∀ x, (spec D c).Der true (.app .stoup v : Reg (sig D) _ (.arr (bitTy D)))
      (γ, x) .unit (star {emp} {emp}) (fun _ => {emp}) := by
    intro x
    rw [star_emp]
    exact .app (.stoup (C := spec D c) (Q := fun _ => {emp}))
  have h := Spec.Der.op (C := spec D c) (f := none) (v := .var .z) (.inl ()) {emp} k
  change (spec D c).Der true (P := .reg) _ γ .unit (star {emp} {emp}) _ at h
  rwa [star_emp] at h

theorem typed :
    (spec D c).Typed (forward D) (fun _ _ => {emp}) (fun _ _ => {emp}) ∧
    (spec D c).Typed (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  ⟨typed_jump D c _, typed_jump D c _⟩

theorem only_left (ok : (spec D c).Valid) (a : Input D) :
    Triple {emp} (c a) (fun b => {h | b = .inl () ∧ h = emp}) := by
  have h := triple_inter (ok none a (.inl ())) (ok none a (.inr ()))
  refine triple_mono h (fun _ m => m) ?_
  rintro (_ | _) w ⟨h₀, h₁⟩
  · exact ⟨rfl, h₀⟩
  · change w = emp at h₀
    change w = Heap.cell a.1 a.2 at h₁
    have eq := congrArg (fun u : D.State => u.get a.1) (h₀.symm.trans h₁)
    rw [Heap.cell, Heap.get_put] at eq
    cases eq

theorem equivalent (ok : (spec D c).Valid) :
    (spec D c).Equivalent (forward D) (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) := by
  rintro γ ⟨⟩
  obtain ⟨p, q⟩ := typed D c
  refine ⟨Spec.der_sound ok (p γ .unit), Spec.der_sound ok (q γ .unit), ?_⟩
  simp only [forward, constant, Spec.run, Spec.eval, Interp.interpL, Interp.interpP, Interp.var]
  change Agree {emp} (seq (c γ.2) ret) (seq (c γ.2) (fun _ => ret (.inl ())))
  apply agree_seq (only_left D c ok γ.2) (fun _ _ _ _ _ => rfl)
  rintro b _ ⟨rfl, _⟩ _ _ _
  rfl

private noncomputable def extra : Call D := fun a =>
  seq (Ghost.inhale {Heap.cell a.1 a.2}) fun _ => ret (.inr ())

private theorem valid_extra : ValidUp (spec D (extra D)) := by
  rintro (_ | f) a e
  · change Triple (star {emp} Set.univ)
      (seq (Ghost.inhale {Heap.cell a.1 a.2}) (fun _ => ret (Sum.inr ()))) (upPost ((probe D a).post e))
    apply triple_seq (triple_frame (Ghost.inhale_valid {Heap.cell a.1 a.2}) Set.univ)
    intro _
    apply triple_mono (triple_ret (upPost ((probe D a).post e)) (.inr ())) _ (fun _ _ h => h)
    cases e with
    | inl => exact fun w _ => ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩
    | inr => exact fun _ h => h
  · exact triple_frame (valid D f a e) Set.univ

private theorem distinct (a : Input D) :
    seq (extra D a) ret emp ≠ seq (extra D a) (fun _ => ret (.inl ())) emp := by
  intro e
  simp only [extra, seq_assoc, ret_seq] at e
  let P : Bit × D.State → Prop := fun z => z.1 = .inl ()
  have t : Catastrophic.wp P (seq (Ghost.inhale {Heap.cell a.1 a.2})
      (fun _ => ret (.inl ())) emp) := by
    rw [seq, Catastrophic.wp_bind]
    rintro _ _ _ rfl
    rfl
  rw [← e, seq, Catastrophic.wp_bind] at t
  have := t ((), Heap.cell a.1 a.2) ⟨_, rfl, join_emp _⟩
  cases this _ rfl

theorem not_at (a : Input D) {U : Set D.State} (hu : emp ∈ U)
    {Q : Post D.State Bit} {fr : Bool} {G : (spec D c).Schemas}
    (hg : ∀ {L} (p q : (spec D c).Point L) F, G p q F → uniform D c p q F) :
    ¬ (spec D c).EqDer G false fr
      ⟨forward D, ((), a), .unit⟩ ⟨constant D, ((), a), .unit⟩ U Q := by
  intro h
  let d : Actions (spec D c) := (spec D (extra D)).impl.eop
  have m : (replace (spec D c) d).Models (transport d G) := by
    rintro _ _ _ _ ⟨p, q, k, rfl, rfl⟩
    exact hg p q _ k (extra D)
  have e := equal_up (C := replace (spec D c) d) (valid_extra D) m (change_model d h)
  have eq := e.2.2 emp ⟨emp, emp, hu, trivial, join_emp _⟩ emp emp (join_emp _)
  simp only [forward, constant, point, Spec.Point.eval, Spec.eval, Interp.interpL,
    Interp.interpP, Interp.var] at eq
  exact distinct D a eq

end Silmaril.SSA.PowersetC1.Proofs
