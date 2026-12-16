module

public import Silmaril.Wasm.Execution.ForthEngine.Device.View.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.View.Correct

/-! # Provider state as a view of the current store -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core

variable {H : Type} {n base addr : Nat} {s t : Store H} {d : State}

theorem view_live (live : Live n base addr s d) {i : Cell} (hi : i.toNat < n) :
    view n addr s i = d i := View.Proofs.view_live live hi

theorem view_outside (s : Store H) {i : Cell} (hi : n ≤ i.toNat) :
    view n addr s i = 0 := by simp [view, Nat.not_lt_of_ge hi]

/-- The view is the unique model state with zero extension. -/
theorem view_eq (live : Live n base addr s d) (outside : ∀ i, n ≤ i.toNat → d i = 0) :
    view n addr s = d := View.Proofs.view_eq live outside

/-- Linkage, memory32 and the allocation size suffice, even for nonzero cells
and arbitrary page padding. -/
theorem invariant_iff :
    invariant n base addr s ↔
      Installed n s base addr ∧ valid n ∧ ∃ mi, s.mems[addr]? = some mi ∧
        mi.type.address = .i32 ∧ mi.bytes.size = pages n * 65536 :=
  View.Proofs.invariant_iff

theorem live_invariant (live : Live n base addr s d) : invariant n base addr s := by
  obtain ⟨mi, hm, rep⟩ := live.memory
  exact invariant_iff.mpr ⟨live.installed, rep.valid, mi, hm, rep.mem32, rep.size⟩

theorem view_zero (hn : valid n) (s : Store H) :
    view n s.mems.length (initStore n s) = State.zero :=
  view_eq (initial_live hn s) (fun _ _ => rfl)

theorem invariant_initial (hn : valid n) (s : Store H) :
    invariant n s.funcs.length s.mems.length (initStore n s) :=
  live_invariant (initial_live hn s)

/-- The exact update of the provider memory commutes with reading the view,
including after a bounds trap. -/
theorem view_post (hi : invariant n base addr s) (q : Call) :
    view n addr (post n addr s q) = (step n (view n addr s) q).1 :=
  View.Proofs.view_post hi q

theorem invariant_post (hi : invariant n base addr s) (q : Call) :
    invariant n base addr (post n addr s q) :=
  live_invariant (post_live hi q)

/-! ## Changes elsewhere in the store -/

theorem view_transport (n : Nat) (hm : t.mems[addr]? = s.mems[addr]?) :
    view n addr t = view n addr s := by unfold view; rw [hm]

theorem invariant_transport (hi : invariant n base addr s) (hf : s.funcs <+: t.funcs)
    (hm : t.mems[addr]? = s.mems[addr]?) : invariant n base addr t :=
  live_invariant (live_transport hi hf hm)

theorem view_setMem (n : Nat) (s : Store H) {ma : Nat} (hne : ma ≠ addr) (mi : MemInst) :
    view n addr (s.setMem ma mi) = view n addr s :=
  view_transport n (List.getElem?_set_ne hne)

theorem invariant_setMem (hi : invariant n base addr s) {ma : Nat} (hne : ma ≠ addr)
    (mi : MemInst) : invariant n base addr (s.setMem ma mi) :=
  live_invariant (Live.setMem hi hne mi)

theorem view_initialize (n addr : Nat) (s : Store H) (vm : ModuleInst) (count : Nat) :
    view n addr (Register.installed s vm count) = view n addr s := rfl

theorem invariant_initialize (hi : invariant n base addr s) (vm : ModuleInst) (count : Nat) :
    invariant n base addr (Register.installed s vm count) :=
  live_invariant (Live.initialize hi vm count)

end Silmaril.Wasm.Execution.ForthEngine.Device
