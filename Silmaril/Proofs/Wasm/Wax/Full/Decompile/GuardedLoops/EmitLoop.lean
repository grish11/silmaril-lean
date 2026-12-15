module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Names
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Dispatch
import Silmaril.Wasm.Wax.Full.Compile.Lower.Labels.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

namespace Slots

open GuardedLoops.Slots
open Lower Target
open GuardedLoops.Source (Site)

def advanceState (c : Cursor) (s : LState) : Op → LState
  | .bind => install c s
  | _ => s

theorem nextMatch {c s} (h : Matches c s) (a : Op) :
    Matches (advance c a) (advanceState c s a) := by
  cases a
  · exact installs h
  all_goals exact h

attribute [local cbv_opaque] List.lookup name pool Namespace.add
set_option maxRecDepth 8192

theorem emitOne (m : LocatedOp) (j : Nat) (rest : List LowerLane) (t : Typing)
    {c s} (h : Matches c s) :
    Source.emitArm rest (typed j m) t s =
      .ok (pair (R := .text) ref (edge c m.1), advanceState c s m.1) := by
  have ha : s.ns.add "n" = (name c.next, pool (c.count + 1)) := by rw [h.ns]; exact allocate _
  rcases m with ⟨_ | _ | _, z⟩ <;> repeat' (cbv; first | erw [ha] | erw [h.n] | erw [h.k])
  all_goals cbv

end Slots

open Lower Target
open GuardedLoops.Slots (ref name Cursor)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots (restore Matches)
open GuardedLoops.Source (LoopSites)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (typedStep typedGet store cell)

def chosen (g b : Nat) (ts : List TypedInstr) (l : LoopSites) (s : LState) : String :=
  let used := s.labels ++ labelsIn (typedGet "n" l.guard g :: typedStep l.step l.operator b :: ts)
  freshLoopLabel.pick used (used.length + 1) 1

theorem fresh {s : LState} (hs : "e" ∈ s.labels) (g b ts l) : chosen g b ts l s ≠ "e" := by
  let avoid := labelsIn (typedGet "n" l.guard g :: typedStep l.step l.operator b :: ts)
  obtain ⟨j, _, _, pick, unused, _⟩ := Lower.Labels.fresh ⟨{}, {}⟩ s avoid
  change Except.ok (chosen g b ts l s, s) = _ at pick
  rw [(Prod.mk.inj (Except.ok.inj pick)).1]
  exact fun eq => unused (by simp [eq, hs])

def entered (s : LState) (x : String) := {s with labels := x :: s.labels}

attribute [local cbv_opaque] freshLoopLabel.pick List.lookup name store Nat.add List.flatten
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem emitLoop (rest : List LowerLane) (info : TypeInfo) (g b n : Nat) (ts : List TypedInstr) (l : LoopSites)
    {c d : Cursor} {s v : LState} {chunks : List (List TInstr)} (hs : Matches c s) (hr : s.retLabel = none)
    (hv : Matches d v) (hi : 3 + b < n)
    (he : ts.mapM (Source.emitArm rest) ⟨store n, info⟩ (entered s (chosen g b ts l s)) = .ok (chunks, v)) :
    let x := chosen g b ts l s
    Source.emitWhile rest (typedLoop g b ts l) ⟨store n, info⟩ s =
      .ok ([around c.active x (chunks.flatten ++ tailText d.active x)], restore s v) := by
  obtain ⟨ns, locs, alloc, ret, ll⟩ := s
  change ret = none at hr
  subst ret
  have ht := cell hi
  have hn := hs.n
  have hw := hv.n
  have hk := hv.k
  conv at he => lhs; unfold Source.emitArm; cbv
  conv at ht => lhs; cbv
  conv at hn => lhs; cbv
  conv at hw => lhs; cbv
  conv at hk => lhs; cbv
  repeat' (cbv; first | erw [hn] | erw [he] | erw [hw] | erw [hk] | erw [ht])
  cbv
  generalize labelsIn _ = avoid
  generalize chunks.flatten = body
  cases body <;> simp [List.append_assoc]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
