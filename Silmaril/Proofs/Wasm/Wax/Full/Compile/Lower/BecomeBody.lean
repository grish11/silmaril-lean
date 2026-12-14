module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeBody.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeEnv.Thms
import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeReads.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeBody

open Silmaril.Wasm.Wax.Full Elab Lower Lower.BecomeEnv Lower.BecomeReads Lower.BecomeBody

private theorem get_events (id : Ident) (loc : Loc) :
    holeEvents (.mk (.get id) loc {}) = [(false, loc)] := by
  rw [holeEvents_eq]
  rfl

private theorem noHoles (p : Site) :
    (holeEvents p.source).filter (·.1) = [] := by
  have reads (rs : List Read) :
      ((rs.map Read.source).flatMap holeEvents).filter (·.1) = [] := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [Read.source, get_events, ih]
  rw [holeEvents_eq]
  simp [Site.source, Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children,
    List.filter_append, reads, get_events]

private theorem end_empty (h : Hooks) (loc : Loc) (rets : Array Cell)
    (m : ModuleEnv) (s : State) :
    checkEnd h loc false #[] rets m s = .ok ((), s) := by
  simp [checkEnd, checkValues]
  rfl

private def start (s : State) : State :=
  { s with reachable := true, holes := [], blockArgs := #[] }

private def finish (s : State) (store : Store) : State :=
  { s with reachable := false, blockArgs := #[], seqUninit := [], store }

-- The tail call takes neither holes nor block arguments. It bypasses trailing
-- check mode and resets the stack to a polymorphic base.
private theorem singleton (recur : Instr Loc → ElabM TypedInstr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (m : ModuleEnv) (s : State) (p : Site) (i : TypedInstr) (store : Store)
    (empty : s.uninit = [])
    (step : recur p.source m (start s) =
      .ok (i, { start s with store, reachable := false })) :
    seqWith recur [p.source] tr {} m s = .ok (([i], #[], false), finish s store) := by
  have hc : countHoles p.source = 0 := by simp [countHoles, noHoles]
  have ha : statementArgs 0 p.source.desc = 0 := rfl
  have ht : classifyTrailing p.source.desc = false := rfl
  have hp : stackPolymorphic p.source.desc = true := rfl
  have hi : inlineStatement p.source.desc = false := rfl
  simp only [seqWith, List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
    hc, Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, Array.size_empty, ha, ht, Bool.and_false,
    Bool.false_eq_true, List.zip_nil_right]
  cases tr <;>
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure,
    StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    Bool.not_false, hi, Bool.false_eq_true, ↓reduceIte] <;>
  simp only [start, empty] at step <;>
  simp only [step, stackAfter, hp, Bool.true_or, ↓reduceIte, finish, empty] <;> rfl

private def frame (s : State) : LabelInfo := ⟨none, some s.returns, [], false⟩

private theorem inFrame (cfg : Config) (m : ModuleEnv) (s : State)
    (p : Site) (i : TypedInstr) (store : Store) (single : Option IValType)
    (empty : s.uninit = [])
    (step : let t := start { s with labels := frame s :: s.labels }
      ((elabWith cfg p.source).run m).run t = .ok (i, { t with store, reachable := false })) :
    withLabel none (some s.returns) ((mkHooks cfg).elabSeqAt single [p.source]) m s =
      .ok ((([i], #[], false), frame s), finish s store) := by
  let t := { s with labels := frame s :: s.labels }
  have seq : (mkHooks cfg).elabSeqAt single [p.source] m t =
      .ok (([i], #[], false), finish t store) :=
    singleton _ _ _ _ _ _ _ empty step
  generalize (mkHooks cfg).elabSeqAt single [p.source] = k at seq ⊢
  change (k m t >>= _) = _
  rw [seq]
  rfl

private theorem body (cfg : Config) (m : ModuleEnv) (s : State) (f : Decl)
    (p : Site) (i : TypedInstr) (store : Store) (src : f.body = [p.source])
    (empty : s.uninit = [])
    (step : let t := start { s with labels := frame s :: s.labels }
      ((elabWith cfg p.source).run m).run t = .ok (i, { t with store, reachable := false })) :
    elabFuncWithBody cfg f.sig.source.results f.body f.id.loc none s.returns m s =
      .ok ([i], finish s store) := by
  rw [src]
  let single := if f.sig.hasResult then some (⟨.i32, none⟩ : IValType) else none
  have seq := inFrame cfg m s p i store single empty step
  have last := end_empty (mkHooks cfg) f.id.loc s.returns m (finish s store)
  unfold elabFuncWithBody
  generalize (mkHooks cfg) = hooks at *
  cases hr : f.sig.hasResult <;> simp only [Signature.source, single, hr, Bool.false_eq_true,
    ↓reduceIte] at seq ⊢
  all_goals
    change (withLabel none (some s.returns) (hooks.elabSeqAt _ [p.source]) m s >>= _) = _
    rw [seq]
    change (checkEnd hooks f.id.loc false #[] s.returns m (finish s store) >>= _) = _
    rw [last]
    rfl

private theorem noLocals (t : Signature) : (lowerEntry t).allocated = [] := by
  let add (s : LState) (a : Param) :=
    let (w, ns) := s.ns.add a.name
    { s with ns, locals := (a.name, w) :: s.locals }
  have fold (ps : List Param) (s : LState) : (ps.foldl add s).allocated = s.allocated := by
    induction ps generalizing s with
    | nil => rfl
    | cons a ps ih => rw [List.foldl_cons, ih]
  simp only [lowerEntry, Signature.source, List.foldl_map]
  exact fold t.ps {}

private theorem lowerOne (t : Typing) (d : Decl) (i : TypedInstr)
    (lower : TypedInstr → LowerM (List Target.TInstr)) (code : List Target.TInstr)
    (step : ((lower i).run t).run (lowerEntry d.sig) = .ok (code, lowerEntry d.sig)) :
    ([i].mapM lower) t (lowerEntry d.sig) = .ok ([code], lowerEntry d.sig) := by
  rw [List.mapM_cons]
  change (lower i t (lowerEntry d.sig) >>= _) = _
  simp only [ReaderT.run, StateT.run] at step
  rw [step]
  rfl

open Binary.MultiFnFrame.LocalReads

private theorem unhinted (xs : List Silmaril.Wasm.LocalIdx) (j : Silmaril.Wasm.FuncIdx) :
    Target.detachHints (tailBody xs j) = (tailBody xs j, []) := by
  have loop (n : Nat) :
      Target.detachList (tailBody xs j) n = (tailBody xs j, n + xs.length + 1, []) := by
    induction xs generalizing n with
    | nil => simp [tailBody, target, Target.detachList, Target.detachInstr]
    | cons x xs ih =>
      change Target.detachList (.localGet x.toNat :: tailBody xs j) n = _
      simp only [Target.detachList, Target.detachInstr, ih]
      simp [tailBody, target, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  simp [Target.detachHints, loop]

theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (k : Nat) (j : Silmaril.Wasm.FuncIdx) (f g : Decl)
    (caller : fs[k]? = some f) (callee : fs[j.toNat]? = some g)
    (p : Site) (call : Call p f g) (src : f.body = [p.source])
    (R : Reuse) (L : Lower.GC.LEnv) (us : Resolve.TypeUses)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    Compiles ts fs k j f g p R L us F := by
  obtain ⟨_, a, b, tys, m, s, setup, prep, names, runs, valid⟩ :=
    Lower.BecomeEnv.checked ts fs ord k j f g caller callee p call R L (fun _ => []) us F
  let fr := funcRefsOf (fields ts fs) false
  let cfg := configWith fr
  let info := { typeInfo tys with remap := R.remap }
  let store := (p.after f.sig.ret s).store
  let i := p.typed s.store.nodes.size
  let t := start { s with labels := frame s :: s.labels }
  -- The label and sequence bookkeeping leave all preparation facts intact.
  have step : ((elabWith cfg p.source).run m).run t = .ok (i, { t with store, reachable := false }) :=
    (Lower.BecomeReads.expression p f.sig.ret fr m t L info _ _ us j prep names).1
  have cont := body cfg m s f p i store src setup.bindings.initialized step
  obtain ⟨_, size, low, resolved⟩ := runs
  have one := lowerOne ⟨store, info⟩ f i (lowerWith (lanesWith L)) (p.text info) low
  refine ⟨a, b, tys, m, s, setup, ?_, ?_, ?_, resolved, unhinted .., valid⟩
  · rw [← setup.bindings.size, setup.elaboration, cont]
    rfl
  · rw [← setup.bindings.size]
    exact size
  · rw [← setup.bindings.size, setup.lowering, one]
    simp [Except.map, noLocals, info]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeBody
