module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Deterministic

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Proofs

open SSA.TypeModel (Reach)
open Silmaril.SSA.RVSDG.NestedTheta.Institution
open Silmaril.SSA.RVSDG.MLIR.Graph
open Feedback (Code)
open Relation (ReflTransGen)

variable {V : Type} {A : Stateless.Signature.{0,0} V} (m : Stateless.Model.{0,0,0} A)
  {g : Scope V} {a b : Row V}

private abbrev profile := deterministic (stateless m)

private theorem seq_ok {X Y : Type} (u : Set ((Empty × Unit) ⊕ (X × Unit)))
    (k : X × Unit → Set ((Empty × Unit) ⊕ (Y × Unit))) (y : Y) :
    Sum.inr (y, ()) ∈ sequence u k ↔ ∃ x, Sum.inr (x, ()) ∈ u ∧ Sum.inr (y, ()) ∈ k (x, ()) := by
  constructor
  · rintro ⟨⟨e, _⟩ | ⟨x, _⟩, h, h'⟩
    · exact e.elim
    · exact ⟨x, h, h'⟩
  · rintro ⟨x, h, h'⟩
    exact ⟨.inr (x, ()), h, h'⟩

private theorem feedback_iff (body : Code A.pure [a] (.control 2 :: a))
    (hb : ∀ x y, Sum.inr (y, ()) ∈ run (profile m) body (x, .unit) () ↔
      Feedback.Block.Exec m body (x, .unit) y)
    (x y : Data (profile m) a) :
    Reach (activation (profile m) (run (profile m) body)) (x, ()) (.inr (y, ())) ↔
      Feedback.FeedbackReturns (fun x y => Feedback.Block.Exec m body (x, .unit) y) x y := by
  let f := activation (profile m) (run (profile m) body)
  let R := Feedback.Restart (fun x y => Feedback.Block.Exec m body (x, .unit) y)
  have step (p q : Carry (profile m) a) : backedge f p q ↔ R p.1 q.1 :=
    (activation_iff _ _ _ _).trans (hb _ _)
  have exit (p : Carry (profile m) a) : Sum.inl (Sum.inr (y, ())) ∈ f p ↔
      Feedback.Block.Exec m body (p.1, .unit) (.cons ⟨0⟩ y) :=
    (activation_iff _ _ _ _).trans (hb _ _)
  rw [reach_iff]
  constructor
  · rintro ⟨p, path, h⟩
    refine ⟨p.1, ?_, (exit p).1 h⟩
    clear h
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((step _ _).1 h)
  · rintro ⟨z, path, h⟩
    refine ⟨(z, ()), ?_, (exit (z, ())).2 h⟩
    clear h
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((step _ _).2 h)

theorem stateless_iff (c : Code A.pure g b) (env : Env (deterministic (stateless m)) g)
    (y : Data (deterministic (stateless m)) b) :
    Sum.inr (y, ()) ∈ run (deterministic (stateless m)) c env () ↔ Feedback.Block.Exec m c env y := by
  induction c with
  | «yield» w =>
    erw [run, Feedback.Block.Exec, Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq]
    exact ⟨fun h => h.1.symm, fun e => ⟨e.symm, rfl⟩⟩
  | prim f w k ih =>
    erw [run, Feedback.Block.Exec]
    change Sum.inr (y, ()) ∈ sequence {Sum.inr (m.run f (w.read .nil env), ())} _ ↔ _
    erw [sequence_singleton]
    exact ih _ _
  | choose w arms k ha hk =>
    erw [run, Feedback.Block.Exec]
    cases hw : w.read .nil env with
    | cons i x =>
      erw [hw]
      exact (seq_ok _ _ y).trans (exists_congr fun z => and_congr (ha i.down _ z) (hk _ y))
  | feedback w body k hb hk =>
    erw [run, Feedback.Block.Exec]
    exact (seq_ok _ _ y).trans (exists_congr fun z =>
      and_congr (feedback_iff m body (fun _ _ => hb _ _) _ z) (hk _ y))

theorem stateless_productive (body : Code A.pure [a] (.control 2 :: a))
    (x : Data (deterministic (stateless m)) a) :
    InfiniteTrace (backedge (activation (deterministic (stateless m))
      (run (deterministic (stateless m)) body))) (x, ()) ↔ Feedback.Productive body m x := by
  let f := activation (profile m) (run (profile m) body)
  have step (p q : Carry (profile m) a) :
      backedge f p q ↔ Feedback.Restart (Feedback.Block.Returns body m) p.1 q.1 :=
    (activation_iff _ _ _ _).trans (stateless_iff m body _ _)
  exact ⟨fun h => h.map Prod.fst (fun p q e => (step p q).1 e),
    fun h => InfiniteTrace.map (fun z => (z, ())) (fun p q e => (step (p, ()) (q, ())).2 e) h⟩

end Silmaril.MLIRSSA.Ordered.Loops.Proofs
