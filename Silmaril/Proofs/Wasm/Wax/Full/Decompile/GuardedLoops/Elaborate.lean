module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Shallow

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops

section

open Elab
open GuardedLoops.Source (LoopSites readLocal update)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (store cell typedGet typedStep)

attribute [local cbv_opaque] store stack Nat.add Store.make Store.get List.lookup Elab.seqWith
set_option maxRecDepth 8192

attribute [local cbv_opaque] Mode.run Mode.check List.take List.drop

theorem typeLoop (l : LoopSites) {m : Mode} {g k r b v ls bs ts e}
    (get : m.run (readLocal "n" l.guard) e (state g k r ls) =
      .ok (typedGet "n" l.guard g, state (g + 1) k r ls))
    (same : bs.length = ts.length)
    (hs : seqWith m.run (bs ++ [update l.step l.operator]) none {} e (state (g + 1) (k + 1) r ls) =
      .ok ((ts ++ [typedStep l.step l.operator b], #[], true), state (3 + (b + 2)) (k + 1) v ls)) :
    elabDescWith cfg m.run m.check (loop bs l) e (state g k r ls) =
      .ok (typedLoop g b ts l, state (3 + (b + 2)) k v ls) := by
  have cg : (store (g + 1)).get g = .valtype i32 := cell (by omega)
  have stk (w) : stack (k + 1) w = anon :: stack k w := by simp [stack, List.replicate_succ]
  unfold state at hs
  rw [stk, stk] at hs
  conv at get => lhs; cbv
  conv at hs => lhs; cbv
  cbv
  erw [get]
  cbv
  erw [cg]
  cbv
  erw [hs]
  have ht (t : TypedInstr) : (ts ++ [t]).take bs.length = ts := by simp [same]
  have hd (t : TypedInstr) : (ts ++ [t]).drop bs.length = [t] := by simp [same]
  conv at hd => intro t; lhs; cbv
  conv at ht => intro t; lhs; cbv
  cbv
  erw [hd]
  cbv
  erw [ht]

end

section

open Elab
open GuardedLoops.Source (LoopSites update)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Source (typedStep)

attribute [local cbv_eval] holeEvents_eq

private theorem ready (j k r ls) : Source.Ready (state j k r ls) := ⟨rfl, rfl, rfl, rfl⟩

theorem runs {p bs} (source : Body p bs) (l : LoopSites)
    {m : Mode} (hm : m.enough (depth p)) {j ls} (h : Slots.Live ls j) (k r : Nat) :
    ∃ ts b v us, Aligned p j b ts ∧ bs.length = ts.length ∧
      ∀ e, Source.Run m.run e (bs ++ [update l.step l.operator]) (state (3 + j) k r ls)
        (ts ++ [typedStep l.step l.operator b]) (state (3 + (b + 2)) k (v + 1) us) := by
  induction source generalizing m j ls k r l with
  | exit z =>
    refine ⟨_, _, r, ls, .exit z j, rfl, fun e => .cons ?_ (ready ..) (exitOne hm z j k r e h)
      (.cons ?_ (ready ..) (stepOne hm _ _ _ k _ e (Slots.liveMore h 1)) .nil)⟩
    all_goals constructor <;> cbv
  | op a z hyp ih =>
    obtain ⟨ts, b, v, us, g, eq, out⟩ := ih l hm (Slots.livePush h (a, z)) k r
    refine ⟨_, b, v, us, .op a z g, by simp [eq], fun e => .cons ?_ (ready ..)
      (one (Mode.less hm (Nat.zero_le _)) (a, z) j k r e h) (out e)⟩
    cases a <;> constructor <;> cbv
  | @child t q p is bs hq hp iq ip =>
    obtain ⟨u, hu, split⟩ := Mode.split (Mode.less hm (Nat.le_max_left ..))
      (Nat.lt_of_le_of_lt (bodyDepth hq) (loopDepth is t))
    obtain ⟨ts, a, v, _, g, eq, run⟩ := iq t hu (Slots.liveMore h 1) (k + 1) r
    have more : Slots.Live ls (a + 2) := by
      have := g.grows
      rw [show a + 2 = j + (a + 2 - j) by omega]
      exact Slots.liveMore h _
    obtain ⟨ws, b, w, us, f, same, out⟩ := ip l (Mode.less hm (Nat.le_max_right ..)) more k (v + 1)
    refine ⟨_, b, w, us, .child t g f, by simp [same], ?_⟩
    intro e
    have seq := Source.sequenced (run e) (ready ..) (ready ..)
    have guard := getOne (Mode.less hu (Nat.zero_le _)) t.guard (3 + j) k r e h.n
    have child := typeLoop t guard eq seq
    rw [←split] at child
    refine .cons ?_ (ready ..) child (out e)
    constructor <;> cbv

theorem root {p bs} (source : Body p bs) (l : GuardedLoops.Source.Sites) :
    ∃ ts b v, Aligned p 0 b ts ∧ ∀ e, elabAt cfg 99999 (loop bs l.inner) e (Source.entry l) =
      .ok (typedLoop 2 b ts l.inner, state (3 + (b + 2)) 0 (v + 1) (Source.entry l).locals) := by
  let m := Mode.dispatch 99998
  have live : Slots.Live (Source.entry l).locals 0 := ⟨⟨_, rfl, by simp⟩, ⟨_, rfl, by simp⟩⟩
  obtain ⟨ts, b, v, _, g, eq, run⟩ := runs source l.inner (m := m) trivial live 1 0
  refine ⟨ts, b, v, g, ?_⟩
  intro e
  have seq := Source.sequenced (run e) (ready ..) (ready ..)
  have guard := getOne (u := m) trivial l.inner.guard 2 0 0 e (ls := (Source.entry l).locals) ⟨_, rfl, by simp⟩
  have he := typeLoop l.inner guard eq seq
  have begin_ : state 2 0 0 (Source.entry l).locals = Source.entry l := by cbv
  simp only [m, Mode.run, Mode.check, begin_] at he
  rw [elabAt]
  exact he

end

theorem join (h : Elab.Hooks) (l : Loc) (n : Nat) (e : Elab.ModuleEnv) (s : Elab.State) :
    Elab.joinExits h l (#[] :: List.replicate n #[]) e s = .ok (#[], s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Elab.joinExits, List.replicate_succ, List.forIn_cons] at *
    exact ih

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops
