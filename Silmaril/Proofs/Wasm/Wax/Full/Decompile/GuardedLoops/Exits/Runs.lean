module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Atoms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.TypeBlock

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

open Elab GuardedLoops.Source
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (typedStep)
attribute [local cbv_eval] holeEvents_eq

private theorem blockDepth' (x z l bs) : nestDepth (loop bs l) < nestDepth (namedBlock x z l bs) := by
  simp only [namedBlock, Parse.mkI, Instr.ofDesc, nestDepth, descDepth, blockDepth, listDepth]
  omega

/-- Production elaboration charges one frame per while and one per named block. -/
private def height : Tree → Nat
  | .step | .exit _ => 0
  | .before _ p | .op _ p => height p
  | .nest q p => max (height q + 2) (height p)
  | .bare q p => max (height q + 1) (height p)

private theorem room {ns p bs} (a : Arm ns p bs) : height p ≤ listDepth bs := by
  induction a with
  | step | exit => exact Nat.zero_le _
  | before | op => simp only [height, listDepth]; omega
  | @nest ns q p is bs x z l _ _ iq ip =>
    have := loopDepth is l
    have := blockDepth' x z l is
    simp only [height, listDepth]; omega
  | @bare ns q p is bs l _ _ iq ip =>
    have := loopDepth is l
    simp only [height, listDepth]; omega

private theorem ready (j ll ls) : Source.Ready (scopedState j ll ls) := ⟨rfl, rfl, rfl, rfl⟩

private theorem liveAfter {ns q j a ts ls} (h : Slots.Live ls j)
    (g : Typed ns q (j + 1) a ts) : Slots.Live ls (a + 2) := by
  have := g.grows
  rw [show a + 2 = j + (a + 2 - j) by omega]
  exact Slots.liveMore h _

private theorem sequenceRuns {trail ns p bs} (source : Arm ns p bs) (l : LoopSites)
    {m : Mode} (hm : m.enough (height p)) {j ls} (h : Slots.Live ls j) (u : Counts trail ns) :
    ∃ ts b, ∃ v : Counts trail ns, ∃ us, Typed ns p j b ts ∧ bs.length = ts.length ∧
      ∀ e, Source.Run m.run e (bs ++ [update l.step l.operator]) (scopedState (3 + j) u.labels ls)
        (ts ++ [typedStep l.step l.operator b]) (scopedState (3 + (b + 2)) v.labels us) := by
  induction source generalizing trail m j ls l with
  | step =>
    refine ⟨[], j, u, ls, .step j, rfl, fun e => .cons ?_ (ready ..) (stepOne hm _ _ _ _ e h) .nil⟩
    constructor <;> cbv
  | exit z g =>
    refine ⟨_, _, _, ls, .exit z j g, rfl, fun e => .cons ?_ (ready ..) (exitOne hm z j g u e h)
      (.cons ?_ (ready ..) (stepOne hm _ _ _ _ e (Slots.liveMore h 1)) .nil)⟩
    all_goals constructor <;> cbv
  | @before ns i name p bs z vis _ _ ih =>
    obtain ⟨ts, b, v, us, g, eq, out⟩ := ih l hm (Slots.liveMore h 1) (u.record i)
    refine ⟨_, b, v, us, .before z vis g, by simp [eq], fun e => .cons ?_ (ready ..)
      (exitOne (Mode.less hm (Nat.zero_le _)) z j vis u e h) (out e)⟩
    constructor <;> cbv
  | op a z hyp ih =>
    obtain ⟨ts, b, v, us, g, eq, out⟩ := ih l hm (Slots.livePush h (a, z)) u
    refine ⟨_, b, v, us, .op a z g, by simp [eq], fun e => .cons ?_ (ready ..)
      (one (Mode.less hm (Nat.zero_le _)) (a, z) j _ e h) (out e)⟩
    cases a <;> constructor <;> cbv
  | @nest ns q p is bs x z t hq hp iq ip =>
    simp only [height] at hm
    have near := Nat.lt_of_le_of_lt (room hq) (loopDepth is t)
    obtain ⟨m₁, h₁, block⟩ := Mode.split (d := height q + 1) (Mode.less hm (by omega))
      (Nat.lt_of_le_of_lt near (blockDepth' x z t is))
    obtain ⟨m₂, h₂, split⟩ := Mode.split h₁ near
    obtain ⟨ts, a, v, _, g, eq, run⟩ := iq t h₂ (Slots.liveMore h 1) (.push x 0 u)
    cases v with
    | push _ k rest =>
      have more := liveAfter h g
      obtain ⟨ws, b, w, us, f, same, out⟩ := ip l (Mode.less hm (by omega)) more rest
      refine ⟨_, b, w, us, .nest x z t g f, by simp [same], ?_⟩
      intro e
      have seq := Source.sequenced (run e) (ready ..) (ready ..)
      have guard := getOne (Mode.less h₂ (Nat.zero_le _)) t.guard (3 + j) (collectedAt x 0 :: u.labels) e h.n
      have child := typeLoop t guard eq seq
      rw [←split] at child
      have scope := typeBlock z t m₁ child
      rw [←block] at scope
      refine .cons ?_ (ready ..) scope (out e)
      constructor <;> cbv
  | @bare ns q p is bs t hq hp iq ip =>
    simp only [height] at hm
    have near := Nat.lt_of_le_of_lt (room hq) (loopDepth is t)
    obtain ⟨m₂, h₂, split⟩ := Mode.split (Mode.less hm (by omega)) near
    obtain ⟨ts, a, v, _, g, eq, run⟩ := iq t h₂ (Slots.liveMore h 1) (.pad u)
    cases v with
    | pad rest =>
      have more := liveAfter h g
      obtain ⟨ws, b, w, us, f, same, out⟩ := ip l (Mode.less hm (by omega)) more rest
      refine ⟨_, b, w, us, .bare t g f, by simp [same], ?_⟩
      intro e
      have seq := Source.sequenced (run e) (ready ..) (ready ..)
      have guard := getOne (Mode.less h₂ (Nat.zero_le _)) t.guard (3 + j) u.labels e h.n
      have child := typeLoop t guard eq seq
      rw [←split] at child
      refine .cons ?_ (ready ..) child (out e)
      constructor <;> cbv

theorem root {x p bs} (a : Arm [x] p bs) (l : Sites) :
    ∃ ts b k, Typed [x] p 0 b ts ∧ ∀ e, elabAt cfg 99999 (loop bs l.inner) e
      { Source.entry l with labels := [⟨some x, none, [], false⟩, anon] } =
      .ok (typedLoop 2 b ts l.inner, scopedState (3 + (b + 2)) [collectedAt x k, anon] (Source.entry l).locals) := by
  let m := Mode.dispatch 99998
  have live : Slots.Live (Source.entry l).locals 0 := ⟨⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩⟩
  obtain ⟨ts, b, v, _, g, eq, run⟩ := sequenceRuns a l.inner (m := m) trivial live (.push x 0 .nil)
  cases v with
  | push _ k rest =>
    cases rest
    refine ⟨ts, b, k, g, ?_⟩
    intro e
    have seq := Source.sequenced (run e) (ready ..) (ready ..)
    have guard := getOne (u := m) trivial l.inner.guard 2 [collectedAt x 0, anon] e
      (ls := (Source.entry l).locals) ⟨_, rfl, by simp⟩
    have he := typeLoop l.inner guard eq seq
    have begin_ : scopedState 2 [collectedAt x 0, anon] (Source.entry l).locals =
        { Source.entry l with labels := [⟨some x, none, [], false⟩, anon] } := by cbv
    rw [begin_] at he
    rw [elabAt]
    exact he

theorem bareRoot {p bs} (a : Arm [] p bs) (l : Sites) :
    ∃ ts b, Typed [] p 0 b ts ∧ ∀ e, elabAt cfg 100000 (loop bs l.inner) e { Source.entry l with labels := [anon] } =
      .ok (typedLoop 2 b ts l.inner, scopedState (3 + (b + 2)) [anon] (Source.entry l).locals) := by
  let m := Mode.dispatch 99999
  have live : Slots.Live (Source.entry l).locals 0 := ⟨⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩⟩
  obtain ⟨ts, b, v, _, g, eq, run⟩ := sequenceRuns a l.inner (m := m) trivial live (.pad .nil)
  cases v with
  | pad rest =>
    cases rest
    refine ⟨ts, b, g, ?_⟩
    intro e
    have seq := Source.sequenced (run e) (ready ..) (ready ..)
    have guard := getOne (u := m) trivial l.inner.guard 2 [anon] e
      (ls := (Source.entry l).locals) ⟨_, rfl, by simp⟩
    have he := typeLoop l.inner guard eq seq
    rw [show scopedState 2 [anon] (Source.entry l).locals = { Source.entry l with labels := [anon] } by cbv] at he
    rw [elabAt]
    exact he

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
