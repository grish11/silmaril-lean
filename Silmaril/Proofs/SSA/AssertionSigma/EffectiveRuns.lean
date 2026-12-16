module

public import Silmaril.SSA.AssertionSigma.Predicates.Thms

/-! Dovetail over proposed lists of intermediate states to semidecide finite exits. -/

public section

namespace Silmaril.SSA.AssertionSigma.Proofs

universe u

variable {X Y : Type u} [Primcodable X] [Primcodable Y]

private abbrev Trace (X Y : Type u) := (X × Y) × List X

private def edge (p : Trace X Y) : X × (Y ⊕ X) :=
  (p.1.1, Option.casesOn p.2.head? (.inl p.1.2) Sum.inr)

private def next (p : Trace X Y) : Unit ⊕ Trace X Y :=
  Option.casesOn p.2.head? (.inl ()) fun x => .inr ((x, p.1.2), p.2.tail)

private theorem edge_prim : Primrec (edge (X := X) (Y := Y)) :=
  (Primrec.fst.comp Primrec.fst).pair (Primrec.option_casesOn (Primrec.list_head?.comp Primrec.snd)
    (Primrec.sumInl.comp (Primrec.snd.comp Primrec.fst)) (Primrec.sumInr.comp Primrec.snd).to₂)

private theorem next_prim : Primrec (next (X := X) (Y := Y)) := by
  have a : Primrec (fun z : Trace X Y × X => ((z.2, z.1.1.2), z.1.2.tail)) :=
    (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.option_casesOn (Primrec.list_head?.comp Primrec.snd)
    (Primrec.const (Sum.inl () : Unit ⊕ Trace X Y)) (Primrec.sumInr.comp a).to₂

variable (f : X → Set (Y ⊕ X))

private def checkEdge (p : Trace X Y) : Part (Unit ⊕ Trace X Y) :=
  Part.map (fun _ => next p) (Part.assert ((edge p).2 ∈ f (edge p).1) fun _ => Part.some ())

private theorem check_partrec (h : REPred (fun p : X × (Y ⊕ X) => p.2 ∈ f p.1)) :
    Partrec (checkEdge f) :=
  (Partrec.comp h edge_prim.to_comp).map (next_prim.to_comp.comp Computable.fst).to₂

omit [Primcodable X] [Primcodable Y] in
private theorem mem_check {p : Trace X Y} {s} :
    s ∈ checkEdge f p ↔ (edge p).2 ∈ f (edge p).1 ∧ s = next p := by
  simp [checkEdge, Part.mem_map_iff, eq_comm]

omit [Primcodable X] [Primcodable Y] in
private theorem run_iff_trace (x : X) (y : Y) :
    y ∈ runs f x ↔ ∃ l, (PFun.fix (checkEdge f) ((x, y), l)).Dom := by
  constructor
  · intro h
    induction h with
    | @done x y a =>
      have m : Sum.inl () ∈ checkEdge f ((x, y), []) := (mem_check f).mpr ⟨a, rfl⟩
      exact ⟨[], (PFun.fix_stop m).1⟩
    | @step x x' y a _ ih =>
      obtain ⟨l, k⟩ := ih
      refine ⟨x' :: l, ?_⟩
      have m : Sum.inr ((x', y), l) ∈ checkEdge f ((x, y), x' :: l) :=
        (mem_check f).mpr ⟨a, rfl⟩
      exact (PFun.mem_fix_iff.mpr (.inr ⟨_, m, ⟨k, rfl⟩⟩)).1
  · rintro ⟨l, h⟩
    induction l generalizing x with
    | nil =>
      exact .done ((mem_check f).mp ⟨PFun.dom_of_mem_fix ⟨h, rfl⟩, rfl⟩).1
    | cons a l ih =>
      have k : () ∈ PFun.fix (checkEdge f) ((x, y), a :: l) := ⟨h, rfl⟩
      have m := ((mem_check f).mp ⟨PFun.dom_of_mem_fix k, rfl⟩).1
      have t : Sum.inr ((a, y), l) ∈ checkEdge f ((x, y), a :: l) :=
        (mem_check f).mpr ⟨m, rfl⟩
      exact SSA.TypeModel.Reach.step m (ih a (PFun.fix_fwd k t).1)

theorem enumerable_runs (h : REPred (fun p : X × (Y ⊕ X) => p.2 ∈ f p.1)) :
    REPred (fun p : X × Y => p.2 ∈ runs f p.1) := by
  have r : {z : Trace X Y | (PFun.fix (checkEdge f) z).Dom} ∈ enumerable _ :=
    (check_partrec f h).fix.dom_re
  exact REPred.of_eq (enumerable_exists r) fun p => (run_iff_trace f p.1 p.2).symm

variable {U : Type u} [Primcodable U] (r : X → Set Y)

theorem enumerable_observable (hr : REPred (fun z : X × Y => z.2 ∈ r z.1)) :
    Observable (enumerable X) (enumerable Y) r := by
  intro Q hq
  have ha : {p : X × Y | p.2 ∈ Q} ∈ enumerable _ := Partrec.comp hq Computable.snd
  exact enumerable_exists (enumerable_inter (P := {z : X × Y | z.2 ∈ r z.1}) hr ha)

theorem enumerable_context (hr : REPred (fun z : X × Y => z.2 ∈ r z.1)) {Q : Set (Y × U)}
    (hq : Q ∈ enumerable (Y × U)) :
    {p : X × U | ∃ y ∈ r p.1, (y, p.2) ∈ Q} ∈ enumerable (X × U) := by
  have a : {z : (X × U) × Y | z.2 ∈ r z.1.1} ∈ enumerable _ :=
    Partrec.comp hr ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have b : {z : (X × U) × Y | (z.2, z.1.2) ∈ Q} ∈ enumerable _ :=
    Partrec.comp hq (Computable.snd.pair (Computable.snd.comp Computable.fst))
  exact enumerable_exists (enumerable_inter a b)

theorem enumerable_graph_iff :
    REPred (fun z : X × Y => z.2 ∈ r z.1) ↔
      ∀ Q ∈ enumerable (Y × Y), {p : X × Y | ∃ y ∈ r p.1, (y, p.2) ∈ Q} ∈ enumerable (X × Y) := by
  constructor
  · exact fun h _ k => enumerable_context r h k
  · intro h
    have a := h {z | z.1 = z.2} (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred.to_re
    exact REPred.of_eq a fun _ => by simp

end Silmaril.SSA.AssertionSigma.Proofs
