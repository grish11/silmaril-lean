module

public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Composition.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment
open Silmaril.Semantics.PwT.Fulfillment.MCA2

variable {P A B : Model} {rf ra rb : RF} {c d e : Event}

private theorem not_self (a : Action) : a.blocks a = false := by
  cases a with | mk label thread => cases label <;> rfl

theorem s6b_of_s6a (l : LabelUnion P A B) (h : Common P rf)
    (ord : S6a P A B rf) : S6b P A B rf := by
  intro d hd e he block c ce
  have delay : delays (A.label d) (B.label e) = true := by simp [delays, block]
  rw [← l.left d hd, ← l.right e he] at block
  rcases ord d hd e he delay with de | rfl | de
  · exact .inl (h.unique de ce)
  · simp [not_self] at block
  · exact blocker_before (h.separated ce) de block

theorem seq_iff_delay (l : LabelUnion P A B) (h : M7 P rf) :
    SequenceOrder P A B rf ↔ DelayOrder P A B := by
  constructor
  · intro ord d hd e he delay
    exact (ord.1 d hd e he delay).elim (fun edge => .inr (h.ordered edge)) id
  · intro ord
    have s : S6a P A B rf := fun d hd e he delay => .inr (ord d hd e he delay)
    exact ⟨s, s6b_of_s6a l h.toCommon s⟩

theorem excludes_earlier (s : S6b P A B rf) (hd : d ∈ A.events) (he : e ∈ B.events)
    (block : (A.label d).blocks (B.label e) = true) (cd : P.dep c d) : ¬ rf c e := by
  intro ce
  rcases s d hd e he block c ce with rfl | dc
  · exact dep_irrefl P _ cd
  · exact dep_irrefl P _ (dep_trans P cd dc)

theorem forward_unique {rf' : RF} (l : LabelUnion P A B)
    (h : Common P rf) (k : Common P rf') (s : S6b P A B rf) (t : S6b P A B rf')
    (hc : c ∈ A.events) (hd : d ∈ A.events) (he : e ∈ B.events)
    (ce : rf c e) (de : rf' d e) : c = d := by
  have cb : (A.label c).blocks (B.label e) = true := by
    rw [← l.left c hc, ← l.right e he]
    exact (Bool.and_eq_true_iff.mp (h.matching ce)).1
  have db : (A.label d).blocks (B.label e) = true := by
    rw [← l.left d hd, ← l.right e he]
    exact (Bool.and_eq_true_iff.mp (k.matching de)).1
  rcases t c hc e he cb d de with eq | cd
  · exact eq
  rcases s d hd e he db c ce with eq | dc
  · exact eq.symm
  · exact (dep_irrefl P c (dep_trans P cd dc)).elim

theorem m7_iff_parallel (u : Union P A B) (l : LabelUnion P A B)
    (res : RespectsBoth rf A B ra rb) (h : Common P rf) :
    M7 P rf ↔ M7 A ra ∧ M7 B rb ∧ ParallelOrder P A B rf := by
  have a := projects_left u l
  have b := projects_right u l
  constructor
  · intro m
    exact ⟨m7_respects a m res.1, m7_respects b m res.2,
      fun _ _ _ _ de => m.ordered de, fun _ _ _ _ ed => m.ordered ed⟩
  · rintro ⟨ma, mb, ord⟩
    refine ⟨h, ?_⟩
    intro d e de
    rcases (respects_decompose u h.support res d e).mp de with x | x | ⟨cross, _⟩
    · exact ((u.left d e).mpr (ma.ordered x)).2.2
    · exact ((u.right d e).mpr (mb.ordered x)).2.2
    · rcases cross with ⟨hd, _, he, _⟩ | ⟨hd, _, he, _⟩
      · exact ord.forward d hd e he de
      · exact ord.backward e he d hd de

theorem par_source_of_threads {α β : ThreadId} (u : Union P A B) (l : LabelUnion P A B)
    (left : ∀ i ∈ A.events, (A.label i).thread = α)
    (right : ∀ i ∈ B.events, (B.label i).thread = β)
    (h : Common P rf) (ord : ParallelOrder P A B rf)
    (de : rf d e) (diff : (P.label d).thread ≠ (P.label e).thread) : Source P d e := by
  refine ⟨h.matching de, ?_, h.separated de⟩
  rcases (u.events d).mp (h.support de).1 with hd | hd <;>
    rcases (u.events e).mp (h.support de).2 with he | he
  · exact (diff (by rw [l.left d hd, l.left e he, left d hd, left e he])).elim
  · exact ord.forward d hd e he de
  · exact ord.backward e he d hd de
  · exact (diff (by rw [l.right d hd, l.right e he, right d hd, right e he])).elim

end Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2
