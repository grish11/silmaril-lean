module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Bytes
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs

open Silmaril.X86.MemoryModel.Tso
open ExtensionRace.WithFutex (profile)
open ExtensionRace (run)
open AtomicWord.WithFutex (Extra)

variable {T Q : Type} [DecidableEq T] {b : RaceLadder.Model} {i : Nat}

private def Gap (i : Nat) (b : RaceLadder.Model) : (profile T b).model.base.State → Prop :=
  match b with
  | .sc => fun s => s.1 i = none
  | .tso => fun s => Absent i s.1
  | .ra => fun s => Zero i s.1

private theorem effect {s u : (profile T b).model.base.State} {t c r e}
    (ans : (profile T b).model.handle t c r e s u) (gap : Gap i b s) (miss : ¬ supplies i e) :
    ¬ needs i e ∧ Gap i b u := by
  rcases c with c | (c | c) <;> rcases e with e | (e | e)
  · cases b with
    | sc =>
      have plain {m v : Mem} (step : Control.sc t c r e m v) (h : m i = none) :
          ¬ needs i (.inl e) ∧ v i = none := by
        cases FutexDRF.Proofs.sc_step step with
        | load _ _ _ read => exact ⟨fun hit => by rw [missing h hit] at read; contradiction, h⟩
        | store => exact ⟨id, store_miss h miss⟩
        | fence => exact ⟨id, h⟩
        | rmw => cases step.1
      exact plain ans.2.1 gap
    | tso => exact tso_plain ans.2.1 gap miss
    | ra => exact ra_plain ans.2.1.2 gap miss
  · exact ans.elim
  · exact ans.elim
  · exact ans.elim
  · cases b with
    | sc =>
      obtain ⟨rfl, upd⟩ := AtomicWord.sc_iff.mp ans.2.1
      exact atomic_miss upd gap
    | tso =>
      obtain ⟨rfl, _, upd, keep⟩ := AtomicWord.tso_iff.mp ans.2.1
      obtain ⟨no, data⟩ := atomic_miss upd gap.data
      exact ⟨no, data, by rw [keep]; exact gap.pending⟩
    | ra =>
      have atom := ans.2.1
      have no := outside gap.data (AtomicWord.ra_update atom).1
      have keep := AtomicWord.ra_frame atom no
      rw [atom.1]
      exact ⟨no, keep.1.trans gap.stamp, keep.2.trans gap.data⟩
  · cases b <;> exact ans.elim
  · exact ans.elim
  · cases b <;> exact ans.elim
  · cases b with
    | sc => exact ⟨wait_miss ans.2.1 gap, by dsimp only [Gap]; rw [ans.2.2]; exact gap⟩
    | tso | ra => exact ⟨wait_miss ans.2.1 gap.data, by dsimp only [Gap]; rw [ans.2.2]; exact gap⟩

variable {P : Control.Program AtomicWord.WithFutex.interface T Q}
    {es : List (XEvent T ⊕ Extra T)}

private theorem track {x y} (path : Visible.Runs (run (profile T b) P) x es y) (gap : Gap i b x.2)
    (miss : ∀ e ∈ es, ¬ supplies i e) : (∀ e ∈ es, ¬ needs i e) ∧ Gap i b y.2 := by
  obtain ⟨_, steps, rfl⟩ := path
  induction steps with
  | refl => exact ⟨by simp [Visible.events], gap⟩
  | @stepL x z v zs y hz _ ih =>
    cases z with
    | silent t => exact ih (hz.1.2 ▸ gap) miss
    | env =>
      cases b with
      | sc | ra => exact hz.1.2.1.elim
      | tso => exact ih (flush hz.1.2.1 gap) miss
    | effect t e =>
      rw [Visible.events, List.forall_mem_cons] at miss ⊢
      obtain ⟨c, r, _, ans⟩ := hz.1
      obtain ⟨first, next⟩ := effect ans gap miss.1
      obtain ⟨rest, last⟩ := ih next miss.2
      exact ⟨⟨first, rest⟩, last⟩

variable {q q' : Q} {m u : Mem} {s : (profile T b).model.base.State}

theorem unmapped (hole : m i = none) (miss : ∀ e ∈ es, ¬ supplies i e)
    (path : Visible.Runs (run (profile T b) P) (q, (profile T b).initial m) es (q', s)) :
    (∀ e ∈ es, ¬ needs i e) ∧ (∀ u, (profile T b).final s u → u i = none) := by
  have init : Gap i b ((profile T b).initial m) := by
    cases b with
    | sc => exact hole
    | tso => exact ⟨hole, fun _ _ h => nomatch h⟩
    | ra => exact ⟨rfl, hole⟩
  obtain ⟨safe, endGap⟩ := track path init miss
  refine ⟨safe, fun u finish => ?_⟩
  cases b with
  | sc => exact (congrFun finish i).symm.trans endGap
  | tso => exact (congrFun (congrArg XState.memory finish) i).symm.trans endGap.data
  | ra => exact (congrFun finish i).symm.trans endGap.data

theorem earlier_store {pre post : List (XEvent T ⊕ Extra T)} {e : XEvent T ⊕ Extra T}
    (path : Visible.Runs (run (profile T b) P)
      (q, (profile T b).initial m) (pre ++ e :: post) (q', s)) (hole : m i = none) (need : needs i e) :
    ∃ f ∈ pre, supplies i f := by
  by_contra! miss
  have notBoth : ¬ supplies i e := by
    rcases e with e | e
    · cases e <;> first | exact id | exact need.elim
    · exact id
  rw [show pre ++ e :: post = (pre ++ [e]) ++ post by simp] at path
  obtain ⟨⟨z, v⟩, path₁⟩ := RaceUB.visible_prefix path
  have clearWord : ∀ f ∈ pre ++ [e], ¬ supplies i f := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact miss _ hf
    · rwa [List.mem_singleton.mp hf]
  have no := (unmapped hole clearWord path₁).1
  exact no e (by simp) need

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Limits.Proofs
