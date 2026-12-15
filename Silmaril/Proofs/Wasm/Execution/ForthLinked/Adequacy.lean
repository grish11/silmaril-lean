module

public import Silmaril.Proofs.Wasm.Execution.ForthLinked.Providers
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Link
import Silmaril.Wasm.Execution.ForthVM.Thms
import Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter

/-! Lift a local word contract to the whole program and compare finite runs. -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked.Proofs

open Core Numerics Validation SingleThreaded SingleThreaded.Det
open ForthVM (Cell Stack remaining)

variable {H : Type} {P : Profile} {host : HostSemantics H} {o : GrowOracle}
  {s t : Store H} {a b : Nat} {I : Store H → Prop} {code input : Cell} {r : Result}

private theorem exists_aux (word : WordFinishesOn P host a I) (hs : I s)
    (n : Nat) (c : Cell) (st : Stack) (hc : c.toNat < 16 ^ n) :
    ∃ t r, Runs P host a s c st t r := by
  induction n generalizing c st s with
  | zero =>
    have : c = 0 := BitVec.eq_of_toNat_eq (by simpa using hc)
    subst c
    exact ⟨s, _, .answer rfl⟩
  | succ n ih =>
    have bound := ForthVM.remaining_lt hc
    cases h : instruction c st with
    | answer v => exact ⟨s, _, .answer h⟩
    | next st' =>
      obtain ⟨t, r, hr⟩ := ih hs _ st' bound
      exact ⟨t, r, .next h hr⟩
    | external =>
      have call (x : Cell) (tail : Option Cell) (he : instruction c (nonempty x tail) = .external) :
          ∃ t r, Runs P host a s c (nonempty x tail) t r := by
        obtain ⟨t, r, step, answer⟩ := word s x hs
        rcases answer with ⟨y, rfl, ht⟩ | abrupt
        · obtain ⟨u, q, hr⟩ := ih ht _ (nonempty y tail) bound
          exact ⟨u, q, .word he step hr⟩
        · exact ⟨t, r, .abrupt he step abrupt⟩
      cases st with
      | empty => exact ⟨s, _, .empty h⟩
      | one x => exact call x none h
      | two x y => exact call x (some y) h

theorem exists_run (word : WordFinishesOn P host a I) (hs : I s) (code input : Cell) :
    ∃ t r, Runs P host a s code (.one input) t r :=
  exists_aux word hs 8 code (.one input) code.isLt

theorem adequate (hi : Installed s a b) (word : WordFinishesOn (profile o) noHost a I)
    (hs : I s) :
    Runs (profile o) noHost a s code (.one input) t r ↔
    Entry.Finishes (profile o) noHost (invoke s b [.i32 code, .i32 input]) ⟨t, {}, r.toAdmin⟩ r := by
  refine ⟨fun run => ⟨invoke_steps keeps hi run, rfl⟩, fun end_ => ?_⟩
  obtain ⟨u, q, run⟩ := exists_run word hs code input
  obtain ⟨hd, hq⟩ := (finishes_iff hi run).mp end_
  have : t = u := congrArg Config.store hd
  subst t
  subst r
  exact run

theorem linked_ok (hs : StoreOk s) (ha : ExternAddrOk s (.func a) (.func wordType)) :
    StoreOk (linked s a) := by
  obtain ⟨_, ⟨ht, _⟩, _⟩ := Instantiate.ok divHost_ok hs (instantiate (profile neverFail) divHost ha)
  exact ht

theorem example_store_ok (e : Example) (H : Type) : StoreOk (e.store H) := by
  have empty : StoreOk ({} : Store H) := by constructor <;> simp
  obtain ⟨_, ⟨ht, _⟩, _⟩ := Instantiate.ok divHost_ok empty
    (example_instantiate (profile neverFail) divHost e)
  exact ht

theorem invoke_typed (hs : StoreOk s) (hi : Installed s a b) (code input : Cell) :
    ConfigOk (invoke s b [.i32 code, .i32 input]) [.num (.int .i64)] := by
  obtain ⟨fi, ps, rs, hf, he, ok⟩ := Core.invoke_ok hs (Proofs.invoke_ok hi code input)
  have he' : Expand entryType (Ty.funcOf [.i32, .i32] [.i64]) := Expand.iff.mpr rfl
  rw [hi.entryAt] at hf
  cases hf
  cases Expand.det he he'
  exact ok

theorem not_diverges (hi : Installed s a b) (run : Runs (profile o) noHost a s code (.one input) t r) :
    ¬ Diverges (profile o) noHost (invoke s b [.i32 code, .i32 input]) :=
  Intrinsic.noHost_not_diverges_of_normal_form (invoke_steps keeps hi run)
    (fun _ => Exec.BehaviourRefinement.not_step_of_terminal ⟨r, rfl⟩)

theorem runInvoke_complete (hs : StoreOk s) (hi : Installed s a b)
    (run : Runs (profile o) noHost a s code (.one input) t r) :
    ∃ fuel, Exec.runInvoke? o fuel s b [.i32 code, .i32 input] =
      some (⟨t, {}, r.toAdmin⟩, true, some r) := by
  obtain ⟨n, hn⟩ := Exec.InvokeRun.runInvoke?_complete hs (Proofs.invoke_ok hi code input)
    (invoke_steps keeps hi run) (fun _ => Exec.BehaviourRefinement.not_step_of_terminal ⟨r, rfl⟩)
  rw [Exec.BehaviourRefinement.outcome?_eq_some_of_code (r := r) rfl] at hn
  exact ⟨n, hn⟩

end Silmaril.Wasm.Execution.ForthLinked.Proofs
