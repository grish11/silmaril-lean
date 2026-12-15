module

public import Silmaril.Semantics.SparcTso.Evaluation.Defs

public section

namespace Silmaril.Proofs.Semantics.SparcTso.Evaluation

open Silmaril.Semantics Silmaril.Semantics.SparcTso
universe u v w
variable {Loc : Type u} {Loc' : Type v} {Val : Type w}

private theorem binary {A B X Y : Type*} (op : A → A → B)
    {l : X → TPomset Loc Val × A} {r : Y → TPomset Loc Val × A}
    {L R : Set (TPomset Loc Val × A)} (hl : L = Set.range l) (hr : R = Set.range r) :
    {p | ∃ P a Q b, (P, a) ∈ L ∧ (Q, b) ∈ R ∧ p = (Pomset.par P Q, op a b)} =
      Set.range (fun s : X × Y => evalBinary op (l s.1) (r s.2)) := by
  subst L
  subst R
  apply Set.ext
  intro p
  constructor
  · rintro ⟨P, a, Q, b, ⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
    exact ⟨(x, y), by simp [hx, hy, evalBinary]⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨_, _, _, _, ⟨x, rfl⟩, ⟨y, rfl⟩, rfl⟩

theorem value_range (e : VExp Loc Val) : e.ppo = Set.range e.evalPo := by
  induction e with
  | val v => exact Set.ext fun _ => ⟨fun h => ⟨.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | var x => exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h.symm⟩, fun ⟨v, h⟩ => ⟨v, h.symm⟩⟩
  | bin op _ _ hl hr => exact binary op hl hr

theorem test_range (b : BExp Loc Val) : b.ppo = Set.range b.evalPo := by
  induction b with
  | lit t => exact Set.ext fun _ => ⟨fun h => ⟨.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | not b ih =>
    apply Set.ext
    intro p
    constructor
    · rintro ⟨P, t, h, rfl⟩
      rw [ih] at h
      obtain ⟨x, hx⟩ := h
      exact ⟨x, by simp [BExp.evalPo, hx]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(b.evalPo x).1, (b.evalPo x).2, ih.symm ▸ ⟨x, rfl⟩, rfl⟩
  | rel op a b => exact binary op (value_range a) (value_range b)
  | conn op _ _ hl hr => exact binary op hl hr

private theorem relabel_par (f : Loc → Loc') (P Q : TPomset Loc Val) :
    (Pomset.par P Q).relabel (Act.rename f) =
      Pomset.par (P.relabel (Act.rename f)) (Q.relabel (Act.rename f)) := by
  unfold Pomset.relabel Pomset.par
  congr 1
  · funext e d
    cases e <;> cases d <;> rfl
  · funext e
    cases e <;> rfl

theorem value_rename (e : VExp Loc Val) (f : Loc → Loc') (h : Loc' → Val) :
    (e.rename f).evalPo ((e.rename f).snapshot h) =
      Prod.map (Pomset.relabel (Act.rename f)) id (e.evalPo (e.snapshot (h ∘ f))) := by
  induction e with
  | val _ | var _ => rfl
  | bin op a b ha hb =>
    simp only [VExp.rename, VExp.snapshot, VExp.evalPo, ha, hb, evalBinary, Prod.map, id,
      relabel_par]

theorem test_rename (b : BExp Loc Val) (f : Loc → Loc') (h : Loc' → Val) :
    (b.rename f).evalPo ((b.rename f).snapshot h) =
      Prod.map (Pomset.relabel (Act.rename f)) id (b.evalPo (b.snapshot (h ∘ f))) := by
  induction b with
  | lit _ => rfl
  | not b ih => simp only [BExp.rename, BExp.snapshot, BExp.evalPo, ih, Prod.map, id]
  | rel op a b =>
    simp only [BExp.rename, BExp.snapshot, BExp.evalPo, value_rename, evalBinary, Prod.map,
      id, relabel_par]
  | conn op a b ha hb =>
    simp only [BExp.rename, BExp.snapshot, BExp.evalPo, ha, hb, evalBinary, Prod.map, id,
      relabel_par]

end Silmaril.Proofs.Semantics.SparcTso.Evaluation
