module

public import Silmaril.Wasm.Execution.ForthEngine.CheckedPush.Spec
public import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Logic.Words.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Total.Thms
import Silmaril.Wasm.Logic.Hoare.Thms
import Silmaril.Wasm.Behaviour.Refinement.Interpreter
import Silmaril.Wasm.Execution.Core.Inversion.Thms

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Execution.ForthEngine Silmaril.Wasm.Execution.ForthEngine.CheckedPush
  Silmaril.Wasm.Numerics Silmaril.Wasm.Logic.Words Silmaril.Wasm.Logic.Hoare

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s : Store H} {mi : ModuleInst} {ma : Nat} {mt : MemoryType} {B : ByteArray} {limit v : Cell}

private def answer (t : Store H) (g : Frame) (r : Result) : Logic.Core.Post H :=
  fun s f o => s = t ∧ f = g ∧ ∀ b, o.Ends b → b = r.toAdmin

private theorem check_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size) :
    TWP P host s (fr mi [limit, v]) (vals [] ++ expression check)
      (answer s (fr mi [limit, v]) (.values [.i32 (bool32 (decide ((depth B).toNat < limit.toNat)))])) := by
  unfold check
  wbegin
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  apply w_end (m := .total)
  exact ⟨rfl, rfl, fun _ h => h⟩

private theorem commit_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) (lt : (depth B).toNat < limit.toNat) :
    TWP P host s (fr mi [limit, v]) (vals [] ++ expression commit)
      (answer (after s ma mt B limit v) (fr mi [limit, v]) (result B limit)) := by
  have addr : ((depth B) * 16).toNat + 24 = slot B := by
    change limit.toNat ≤ 268435455 at bound
    change ((depth B) * 16).toNat + 24 = 16 * ((depth B).toNat + 1) + 8
    bv_omega
  unfold commit
  wbegin
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  refine w_load (m := .total) hm (a := 4) (arg := ⟨2, 0⟩) header ?_
  wrun
  by_cases room : slot B + 4 ≤ B.size
  swap
  · simp only [after, result, lt, room, and_false, ↓reduceIte]
    apply Wp.intStore_oob (a := .i32) (i := (depth B * 16 : Cell)) (t := .i32) (c := v)
      (us := [.i32 4, .i32 (depth B + 1)]) hm.mem?
    · change B.size < (depth B * 16).toNat + 24 + 4
      omega
    · exact ⟨rfl, rfl, fun _ h => h⟩
  simp only [after, result, lt, room, and_self, ↓reduceIte]
  refine w_store (m := .total) hm (arg := ⟨2, 24⟩) (a := depth B * 16) (v := v) ?_ ?_
  · change (depth B * 16).toNat + 24 + 4 ≤ B.size
    rw [addr]; exact room
  intro hm₁ sz
  refine w_store (m := .total) hm₁ (arg := ⟨2, 0⟩) (a := 4) (v := depth B + 1) (sz.symm ▸ header) ?_
  intro _ _
  wstep
  apply w_end (m := .total)
  refine ⟨?_, rfl, fun _ h => h⟩
  change (s.setMem ma ⟨mt, wr B ((depth B * 16).toNat + 24) v⟩).setMem ma
    ⟨mt, wr (wr B ((depth B * 16).toNat + 24) v) 4 (depth B + 1)⟩ = _
  rw [addr]
  simp [Store.setMem, pushed, Header.offset]

private theorem arm_twp (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    TWP P host s (fr mi [limit, v])
      (expression (if bool32 (decide ((depth B).toNat < limit.toNat)) = 0 then refuse else commit))
      (answer (after s ma mt B limit v) (fr mi [limit, v]) (result B limit)) := by
  by_cases h : (depth B).toNat < limit.toNat
  · simp [h, bool32]
    exact commit_twp hm header bound h
  · simp [result, after, h, bool32]
    exact Wp.of_vals (m := .total) (vs := [.i32 Status.dataLimit.code]) ⟨rfl, rfl, fun _ h => h⟩

private theorem singleton {t : Store H} {f g : Frame} {code : List Admin} {r : Result}
    (h : TWP P host s f code (answer t g r)) :
    Steps P host ⟨s, f, code⟩ ⟨t, g, r.toAdmin⟩ ∧
    AtRest P host ⟨s, f, code⟩ (fun d => d = ⟨t, g, r.toAdmin⟩) := by
  constructor
  · obtain ⟨_, _, _, _, run, ends, rfl, rfl, eq⟩ := wp_of_total h
    exact eq _ ends ▸ run
  · intro d run done
    obtain ⟨_, ends, hs, hf, eq⟩ := atRest_of_hwp h.hwp d run done
    change Config.mk d.store d.frame d.code = _
    rw [hs, hf, eq _ ends]

theorem push_body (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots) :
    let src := Config.mk s (fr mi [limit, v]) (expression push.body)
    let dst := Config.mk (after s ma mt B limit v) (fr mi [limit, v]) (result B limit).toAdmin
    Steps P host src dst ∧ AtRest P host src (fun d => d = dst) := by
  let k := bool32 (decide ((depth B).toNat < limit.toNat))
  obtain ⟨pre, preOnly⟩ := singleton (check_twp (P := P) (host := host) (v := v)
    (limit := limit) hm header)
  obtain ⟨arm, armOnly⟩ := singleton (arm_twp (P := P) (host := host) (v := v) hm header bound)
  have guard : Guard P host s (fr mi [limit, v]) check := by
    intro d h stop
    exact ⟨k, congrArg Config.code (preOnly d h stop)⟩
  constructor
  · apply (guard_iff (yes := commit) (no := refuse) (bt := .value i32) rfl guard
      (LabelExit.result (n := 1) (cont := []) (result B limit))).mpr
    exact ⟨s, _, k, _, pre, arm, LabelExit.result _⟩
  · intro d h stop
    let dst := Config.mk (after s ma mt B limit v) (fr mi [limit, v]) (result B limit).toAdmin
    refine (guard_atRest (yes := commit) (no := refuse) (bt := .value i32)
      (Q := fun c => c = dst) rfl guard ?_ d h stop).2
    intro t g j run e inner done
    have hpre := preOnly _ run (fun _ => Step.not_vals)
    obtain ⟨rfl, rfl, eq⟩ := Config.mk.inj hpre
    have sel : j = k := by cases eq; rfl
    subst j
    have hend := armOnly e inner done
    exact ⟨⟨result B limit, congrArg Config.code hend⟩, hend⟩

theorem expands :
    Validation.Expand signature (.func (.cons .i32 (.cons .i32 .nil)) (.cons .i32 .nil)) :=
  Validation.Expand.iff.mpr rfl

theorem invoke_iff {a : Nat} (hf : s.funcs[a]? = some ⟨signature, mi, .wasm push⟩)
    (hm : MemAt s mi ma mt B) (header : 8 ≤ B.size)
    (bound : limit ≤ maxSlots)
    (dest : Config H) (r : Result) :
    Entry.Finishes P host (invoke s a [.i32 limit, .i32 v]) dest r ↔
      dest = ⟨after s ma mt B limit v, {}, (result B limit).toAdmin⟩ ∧
        r = result B limit := by
  obtain ⟨body, only⟩ := push_body (P := P) (host := host) (v := v) hm header bound
  have spec : ResultExits P host 1 ⟨s, fr mi [limit, v], expression push.body⟩ :=
    resultExits_of_atRest fun d run stop => ⟨result B limit, congrArg Config.code (only d run stop)⟩
  rw [Entry.Invocation.invoke_result_iff (fn := push) hf rfl expands rfl spec]
  constructor
  · rintro ⟨frame, code, _, g, run⟩
    have e := only _ run (fun _ => Step.result_stuck r)
    obtain ⟨store, _, eqCode⟩ := Config.mk.inj e
    refine ⟨?_, ?_⟩
    · change Config.mk dest.store dest.frame dest.code = _
      rw [store, frame, code, eqCode]
    · have h := SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin r
      rw [eqCode, SingleThreaded.Exec.BehaviourRefinement.codeOutcome?_toAdmin] at h
      exact Option.some.inj h.symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_, _, body⟩
    unfold result
    split <;> (try split) <;> rintro vs h <;> cases h <;> rfl

theorem pushed_spec (header : 8 ≤ B.size) (bound : limit ≤ maxSlots)
    (accept : (depth B).toNat < limit.toNat) (room : slot B + 4 ≤ B.size) :
    (pushed B v).size = B.size ∧ (depth (pushed B v)).toNat = (depth B).toNat + 1 ∧
    wd (pushed B v) (slot B) = v ∧
    ∀ a, (8 ≤ a ∨ a + 4 ≤ 4) → (slot B + 4 ≤ a ∨ a + 4 ≤ slot B) →
      wd (pushed B v) a = wd B a := by
  have sep : 8 ≤ slot B := by simp [slot, Loc.address, Lane.offset]
  have first := size_wr v room
  have second : 4 + 4 ≤ (wr B (slot B) v).size := first.symm ▸ header
  unfold pushed
  change limit.toNat ≤ 268435455 at bound
  refine ⟨(size_wr _ second).trans first, ?_, ?_, ?_⟩
  · change (wd (wr (wr B (slot B) v) 4 (depth B + 1)) 4).toNat = _
    rw [wd_wr_same _ second]
    bv_omega
  · exact (wd_wr_ne _ second (.inl sep)).trans (wd_wr_same _ room)
  · exact fun _ h₁ h₂ => (wd_wr_ne _ second h₁).trans (wd_wr_ne _ room h₂)

theorem after_bindings (hm : MemAt s mi ma mt B) :
    (after s ma mt B limit v).funcs = s.funcs ∧
      MemAt (after s ma mt B limit v) mi ma mt
        (if (depth B).toNat < limit.toNat ∧ slot B + 4 ≤ B.size then pushed B v else B) := by
  unfold after
  split
  · exact ⟨rfl, hm.setMem _⟩
  · exact ⟨rfl, hm⟩

end Silmaril.Proofs.Wasm.Execution.ForthEngine.CheckedPush
