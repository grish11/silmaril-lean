module

public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Thms
public import Silmaril.Semantics.PwT.DraftInit.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment
open Silmaril.Semantics.PwT.Fulfillment.MCA2

variable {a : DraftRead} {α : ThreadId} {h : Event} {i : Value} {B P : Model} {rf : RF}

theorem init_rf_iff (s : a.InitSeq α h i B P) :
    (Common P rf ∧ Covers P rf) ↔
      (∀ e ∈ B.events, a.value e = i) ∧ (∀ d e, rf d e ↔ d = h ∧ e ∈ B.events) := by
  obtain ⟨es, put, _⟩ := a.initWrite_spec α h i
  have mem (e) : e ∈ P.events ↔ e = h ∨ e ∈ B.events := by
    simp only [s.union.events, es, List.mem_singleton]
  have write : P.label h = ⟨.store .plain .relaxed a.x i, α⟩ :=
    (s.labels.left h (by simp [es])).trans put
  have read (e) (he : e ∈ B.events) : P.label e = ⟨.load false a.mode a.x (a.value e), α⟩ :=
    (s.labels.right e he).trans (s.read.label e he)
  have onlyWrite (d e) (hd : d ∈ P.events) (block : (P.label d).blocks (P.label e) = true) :
      d = h := by
    rcases (mem d).mp hd with eq | rd
    · exact eq
    · simp [read d rd, Action.blocks, Action.isWrite] at block
  have matching (e) (he : e ∈ B.events) :
      (P.label h).matchesRead (P.label e) = true ↔ a.value e = i := by
    rw [write, read e he]
    simp [Action.matchesRead, Action.blocks, Action.overlaps, Action.loc, Action.val,
      Action.isRead, Action.isWrite]
    exact eq_comm
  constructor
  · rintro ⟨com, cov⟩
    have edge (d e) (de : rf d e) : d = h ∧ e ∈ B.events := by
      have block := (Bool.and_eq_true_iff.mp (com.matching de)).1
      refine ⟨onlyWrite d e (com.support de).1 block, ?_⟩
      rcases (mem e).mp (com.support de).2 with rfl | he
      · simp [write, Action.blocks, Action.isRead] at block
      · exact he
    have hit (e) (he : e ∈ B.events) : rf h e := by
      obtain ⟨d, de⟩ := cov e ((mem e).mpr (.inr he)) (by rw [read e he]; rfl)
      exact (edge d e de).1 ▸ de
    exact ⟨fun e he => (matching e he).mp (com.matching (hit e he)),
      fun d e => ⟨edge d e, fun de => de.1.symm ▸ hit e de.2⟩⟩
  · rintro ⟨values, eqv⟩
    constructor
    · constructor
      · intro d e de
        obtain ⟨eq, he⟩ := (eqv d e).mp de
        exact ⟨(mem d).mpr (.inl eq), (mem e).mpr (.inr he)⟩
      · exact fun ce de => ((eqv _ _).mp ce).1.trans ((eqv _ _).mp de).1.symm
      · intro d e de
        obtain ⟨rfl, he⟩ := (eqv d e).mp de
        exact (matching e he).mpr (values e he)
      · intro d e de c hc block
        exact .inl (.inl ((onlyWrite c e hc block).trans ((eqv d e).mp de).1.symm))
    · intro e he rd
      rcases (mem e).mp he with rfl | he
      · simp [write, Action.isRead] at rd
      · exact ⟨h, (eqv h e).mpr ⟨rfl, he⟩⟩

theorem init_local (s : a.InitSeq α h i B P) (com : Common P rf) (cov : Covers P rf) :
    RespectsBoth rf (a.initWrite α h i) B (fun _ _ => False) (fun _ _ => False) ∧
      SequenceOrder P (a.initWrite α h i) B rf := by
  have eqv := ((init_rf_iff s).mp ⟨com, cov⟩).2
  have es := (a.initWrite_spec α h i).1
  have sa : S6a P (a.initWrite α h i) B rf := by
    intro d hd e he _
    exact .inl ((eqv d e).mpr ⟨by simpa [es] using hd, he⟩)
  refine ⟨?_, sa, s6b_of_s6a s.labels com sa⟩
  have fresh := s.fresh
  constructor <;> intro d e <;> simp [restrict, Inside, eqv, es] <;> grind

theorem init_m7_iff (s : a.InitSeq α h i B P) (com : Common P rf) (cov : Covers P rf) :
    M7 P rf ↔ ∀ e ∈ B.events, P.dep h e := by
  have eqv := ((init_rf_iff s).mp ⟨com, cov⟩).2
  constructor
  · exact fun m e he => m.ordered ((eqv h e).mpr ⟨rfl, he⟩)
  · intro ord
    refine ⟨com, ?_⟩
    intro d e de
    obtain ⟨rfl, he⟩ := (eqv d e).mp de
    exact ord e he

end Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2
