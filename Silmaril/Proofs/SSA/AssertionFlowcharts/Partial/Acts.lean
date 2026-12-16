module

public import Silmaril.SSA.AssertionFlowcharts.Partial.Defs
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

public section

namespace Silmaril.SSA.AssertionFlowcharts.Partial.Proofs

open _root_.SSA Ref Nom AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {l : S.LTy} {k : S.CTy}

theorem fault_step (f : S.EOp) (a : I.ty (S.esrc f)) (h : S.etrg f = .unit) (w : W) :
    (faulting I).mach.step ⟨f, a⟩ w = none := by
  have ne : f ≠ I.sched.ch.kind := by
    intro e
    have one : Subsingleton (I.ty (S.etrg I.sched.ch.kind)) := by
      rw [← e, h]
      exact inferInstanceAs (Subsingleton PUnit)
    exact I.sched.ne (one.elim I.sched.l I.sched.r)
  exact ite_eq_right ne

private abbrev bad (a : I.sig.Act) := ∀ w, (faulting I).M.step a w = none

private def onlyBad (l : S.LTy) : (k : S.CTy) → Sem I l k → Prop
  | .lab _, t => ∀ x, Machine.Acts (bad I) (t x)
  | .reg, t => Machine.Acts (bad I) t

private theorem acts (t : LTm S Γ l k)
    (h : fragment True (fun f => S.esrc f = .unit ∧ S.etrg f = .unit) t) (γ : I.env Γ) :
    onlyBad I l k ((realize I t).den γ) := by
  induction t with
  | stoup => exact fun _ => .ret ..
  | top => exact fun x => x.elim
  | fst _ ih => exact fun x => ih h γ (.inl x)
  | snd _ ih => exact fun x => ih h γ (.inr x)
  | pair _ _ it iu =>
    rintro (x | y)
    · exact it h.1 γ x
    · exact iu h.2 γ y
  | lam _ ih => exact fun x => ih h (γ, x)
  | fix _ _ is' it =>
    exact fun x => (Machine.Acts.dagger (it h.2.2 γ) x).bind (is' h.2.1 γ)
  | app t v ih => exact ih h γ (I.val v γ)
  | let_ v _ ih => exact ih h (γ, I.val v γ)
  | op f v _ ih =>
    have ha : bad I ⟨.inl f, I.val v γ⟩ := fault_step I f _ h.1.2
    exact (Machine.Acts.op ha).bind (fun a => ih h.2 (γ, a))
  | letpair v _ ih => exact ih h ((γ, (I.val v γ).1), (I.val v γ).2)
  | case v _ _ ir is' =>
    simp only [realize, RTm.den]
    cases I.val v γ with
    | inl a => exact ir h.1 (γ, a)
    | inr b => exact is' h.2 (γ, b)
  | abort v => exact (I.val v γ).elim
  | @slet _ _ _ c _ _ it iu =>
    cases c with
    | lab _ => exact fun x => (iu h.2 γ x).bind (it h.1 γ)
    | reg => exact Machine.Acts.bind (iu h.2 γ) (it h.1 γ)

theorem leaf {r : Reg S Γ l} (h : unitActions r) {γ : I.env Γ} {w : W}
    (safe : ¬ (faulting I).M.Faults ((realize I r).den γ) w) : Leaf ((realize I r).den γ) := by
  rcases ((realize I r).den γ).cases with b | e | ⟨a, κ, he⟩
  · exact Or.inl b
  · exact Or.inr e
  · obtain ⟨_, hr, nodes⟩ := acts I r h γ
    exact (safe ⟨_, w, a, κ, .refl .., he, (nodes _ _ _ hr he).1 w⟩).elim

end Silmaril.SSA.AssertionFlowcharts.Partial.Proofs
