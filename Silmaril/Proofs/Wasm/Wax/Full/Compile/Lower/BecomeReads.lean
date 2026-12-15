module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeReads.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.LocalReads.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.TailReads.Thms
import Silmaril.Wasm.Wax.Full.Compile.Lower.Calls.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeHCode.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeReads

open Silmaril.Wasm.Wax.Full Elab Lower.BecomeReads

-- The six earlier production lanes decline without changing the store.
private theorem elabStep (fr : List (String × String × Bool)) (n : Nat)
    (p : Site) (m : ModuleEnv) (s : State) :
    let cfg := configWith fr
    let h := hooksOf cfg (elabAt cfg n) (elabCheckedAt cfg n)
    ((elabAt cfg (n + 1) p.source).run m).run s =
      ((Calls.elabTailCall { Calls.envOf m with funcRefs := fr } h
        p.source (.mk (.get p.func) p.funcLoc {}) (p.reads.map Read.source)).run m).run s := by
  dsimp only
  rw [elabAt]
  generalize elabAt (configWith fr) n = ei, elabCheckedAt (configWith fr) n = ec
  simp only [elabDescWith, Site.source, Instr.desc]
  generalize hooksOf (configWith fr) ei ec = h
  simp only [configWith, List.forIn_cons, List.forIn_nil]
  let i := p.source
  have a : Control.lane.run h i = pure none := rfl
  have b : Methods.lane.run h i = pure none := rfl
  have c : Memory.lane.run h i = pure none := rfl
  have d : Simd.lane.run h i = pure none := rfl
  have e : (GC.lane false).run h i = pure none := rfl
  have g : (Handlers.laneWith (customDescriptors := false)).run h i = pure none := rfl
  simp only [i, Site.source] at a b c d e g
  simp only [a, b, c, d, e, g, pure_bind, Calls.laneWith, Calls.elab?, Instr.desc,
    bind_assoc, map_eq_pure_bind, bind_pure]
  rfl

private theorem resolved (loc : Loc) (m : ModuleEnv) (s : State) (t : IValType)
    (ht : t = Elab.i32 ∨ t = Elab.i64) :
    resolveValType loc t.typ m s = .ok (t, s) := by
  rcases ht with rfl | rfl <;>
    simp [resolveValType, resolveValType.go, Elab.i32, Elab.i64, read, readThe,
      MonadReaderOf.read, MonadReader.read, ReaderT.read, bind, ReaderT.bind, StateT.bind,
      Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

private theorem intType (r : Read) : r.ty = Elab.i32 ∨ r.ty = Elab.i64 := by
  unfold Read.ty; cases r.width <;> simp

private theorem readOne (fr : List (String × String × Bool)) (n : Nat)
    (m : ModuleEnv) (s : State) (r : Read) (hr : r.bound s) :
    elabCheckedAt (configWith fr) (n + 2) r.ty r.source m s =
      .ok (.mk (.get r.name) ⟨#[s.store.nodes.size], r.loc⟩ {},
        { s with store := (s.store.make (.valtype r.ty)).2 }) := by
  obtain ⟨a, hl, hu, ht⟩ := hr
  apply Decompile.Param.elabCheckedAt_settled fr (n + 1) r.ty
    (by rcases intType r with h | h <;> simp [h, Elab.i32, Elab.i64])
    r.source m s _ _ s.store.nodes.size
  · exact fun h => Decompile.Param.checked_decline fr h r.ty _ r.loc {} m s (.inl ⟨_, rfl⟩)
  · exact Decompile.Param.elabAt_get_local _ n _ _ _ m s a r.ty hl ht hu
  · rfl
  · exact Decompile.Param.get_make_new s.store (.valtype r.ty)

-- Appending a root preserves every settled local, including the one just read.
private theorem arguments (h : Hooks) (loc : Loc) (m : ModuleEnv) (s : State)
    (rs : List Read) (hl : ∀ r ∈ rs, r.bound s)
    (one : ∀ (r : Read) (s : State), r.bound s → h.elabChecked r.ty r.source m s =
      .ok (.mk (.get r.name) ⟨#[s.store.nodes.size], r.loc⟩ {},
        { s with store := (s.store.make (.valtype r.ty)).2 })) :
    Calls.elabArgs h loc (rs.map (·.ty.typ)) (rs.map Read.source) m s =
      .ok (typedArgs rs s.store.nodes.size, { s with store := pushReads s.store rs }) := by
  simp only [Calls.elabArgs, List.length_map, beq_self_eq_true, ↓reduceIte]
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    let v := InferredType.valtype r.ty
    let s' := { s with store := (s.store.make v).2 }
    have rest := ih s' (by
      intro a ha
      obtain ⟨b, hb, hu, ht⟩ := hl a (by simp [ha])
      exact ⟨b, hb, hu, Decompile.Param.get_make_old s.store v b.cell _ ht⟩)
    have first := one r s (hl r (by simp))
    have hr := resolved r.loc m s r.ty (intType r)
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, typedArgs]
    simp only [Read.source] at first
    simp only [Read.source, Instr.desc, Instr.info, bind, ReaderT.bind, StateT.bind,
      Except.bind, hr, first, pure, ReaderT.pure, StateT.pure, Except.pure]
    erw [rest]
    simp [pushReads, s', v, Store.make]

private theorem get_pushReads (st : Store) (rs : List Read) (c : Cell) (t : IValType)
    (hc : st.get c = .valtype t) : (pushReads st rs).get c = .valtype t := by
  induction rs generalizing st with
  | nil => exact hc
  | cons r rs ih => exact ih _ (Decompile.Param.get_make_old st (.valtype r.ty) c t hc)

private theorem check32 (h : Hooks) (loc : Loc) (m : ModuleEnv) (s : State) (c : Cell)
    (hc : s.store.get c = .valtype Elab.i32) :
    Calls.checkValue h loc c Elab.i32 m s = .ok ((), s) := by
  simp [Calls.checkValue, checkWith, check, getT, hc, bind, ReaderT.bind, StateT.bind,
    Except.bind, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, Elab.i32, ValType.same]

-- Compare the new result cell (if any) to the caller's original return cell.
private theorem results (h : Hooks) (m : ModuleEnv) (s : State) (p : Site) (ret : Option Cell)
    (prep : p.prepared ret m s) :
    (Calls.resultCells p.loc (p.sig ret).results >>= Calls.checkTail h p.loc) m
      { s with store := pushReads s.store p.reads } = .ok ((), p.after ret s) := by
  obtain ⟨_, _, _, rets, cells⟩ := prep
  cases ret with
  | none =>
    simp [Site.sig, Site.after, Calls.resultCells, Calls.checkTail, rets, get, getThe,
      MonadStateOf.get, StateT.get, bind, ReaderT.bind, StateT.bind, Except.bind,
      liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure, ReaderT.pure,
      StateT.pure, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  | some c =>
    let st := pushReads s.store p.reads
    let v := InferredType.valtype Elab.i32
    let s' := { s with store := (st.make v).2 }
    have hr := get_pushReads s.store p.reads c Elab.i32 (cells c (by simp))
    have hc : s'.store.get c = v := Decompile.Param.get_make_old st v c Elab.i32 hr
    have freshCell : s'.store.get (st.make v).1 = v := Decompile.Param.get_make_new st v
    have chk := check32 h p.loc m s' (st.make v).1 freshCell
    have res : resolveValType p.loc .i32 m { s with store := st } =
        .ok (Elab.i32, { s with store := st }) := resolved _ _ _ _ (.inl rfl)
    have cs : Calls.resultCells p.loc (p.sig (some c)).results m { s with store := st } =
        .ok (#[(st.make v).1], s') := by
      simp [Calls.resultCells, Site.sig, bind, ReaderT.bind, StateT.bind, Except.bind, res,
        pure, ReaderT.pure, StateT.pure, Except.pure, fresh, modifyGet, MonadStateOf.modifyGet,
        s', v]
      rfl
    simp only [st] at cs
    simp only [st, v] at chk
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, cs]
    have rets' : s'.returns = #[c] := rets
    simp [Calls.checkTail, getT, rets', hc, v, chk, get, getThe, MonadStateOf.get, StateT.get,
      bind, ReaderT.bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift, pure, ReaderT.pure, StateT.pure, Except.pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, Site.after]
    simp [s', st, v, rets]

private theorem direct (E : Calls.Env) (h : Hooks) (p : Site) (ret : Option Cell)
    (m : ModuleEnv) (s s' s'' : State)
    (prep : p.prepared ret m s)
    (args : ((Calls.elabArgs h p.loc (p.sig ret).params (p.reads.map Read.source)).run m).run s =
      .ok (typedArgs p.reads s.store.nodes.size, s'))
    (res : (((Calls.resultCells p.loc (p.sig ret).results >>= Calls.checkTail h p.loc).run m).run s') =
      .ok ((), s'')) :
    ((Calls.elabTailCall E h p.source (.mk (.get p.func) p.funcLoc {})
      (p.reads.map Read.source)).run m).run s = .ok (p.typed s.store.nodes.size, s'') := by
  have cls : Calls.classify ⟨fun x => (s.locals.lookup x).isSome,
      fun x => (m.functions.lookup x).isSome, fun x => (E.tables.lookup x).map (·.elem)⟩
      (.mk (.get p.func) p.funcLoc {} : Instr Loc) = .direct p.func := by
    simp [Calls.classify, Instr.desc, prep.1, prep.2.1]
  simp only [ReaderT.run, StateT.run] at args
  simp only [Calls.elabTailCall, Calls.isStackSwitching, Calls.ownsCallee, Instr.desc,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Calls.elabCall, Calls.scope,
    Site.source, Instr.info, Instr.hints, Calls.checkTargets]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure,
    StateT.pure, Except.pure, ReaderT.run, StateT.run, liftM, monadLift, MonadLift.monadLift,
    MonadLiftT.monadLift, Option.bind_none, cls, prep.2.1, args]
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind] at res
  cases hc : Calls.resultCells p.loc (p.sig ret).results m s' with
  | error e => simp [hc] at res
  | ok v =>
    simp only [hc] at res
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, res, ReaderT.pure, StateT.pure,
      pure, Except.pure, Site.typed]

-- The call, argument check and local read occupy three dispatcher levels,
-- independently of the number of operands.
private theorem elaborates (fr : List (String × String × Bool)) (p : Site) (ret : Option Cell)
    (m : ModuleEnv) (s : State) (prep : p.prepared ret m s) :
    ((elabWith (configWith fr) p.source).run m).run s =
      .ok (p.typed s.store.nodes.size, p.after ret s) := by
  obtain ⟨n, hn⟩ : ∃ n, Elab.dispatchFuel = n + 2 + 1 := ⟨Elab.dispatchFuel - 3, rfl⟩
  rw [elabWith, hn, elabStep]
  apply direct _ _ _ _ _ _ { s with store := pushReads s.store p.reads } _ prep
  · exact arguments _ _ m s _ prep.2.2.1 (fun r st hr => readOne fr n m st r hr)
  · exact results _ m s p ret prep

private theorem storeSize (p : Site) (ret : Option Cell) (s : State) :
    (p.after ret s).store.nodes.size = s.store.nodes.size + p.reads.length + ret.toList.length := by
  have push (st : Store) (rs : List Read) :
      (pushReads st rs).nodes.size = st.nodes.size + rs.length := by
    induction rs generalizing st with
    | nil => rfl
    | cons r rs ih =>
      change (pushReads (st.make (.valtype r.ty)).2 rs).nodes.size = _
      rw [ih]
      simp [Store.make, Nat.add_comm, Nat.add_left_comm]
  cases ret <;> simp [Site.after, Store.make, push]

-- The callee has no cells. Only the arguments emit operands before the call.
private theorem lowerStep (L : Lower.GC.LEnv) (n : Nat) (p : Site) (c : Nat)
    (t : Typing) (u : Lower.LState) (code : List (List Target.TInstr))
    (hm : (((typedArgs p.reads c).mapM (Lower.lowerAt (Lower.lanesWith L) n)).run t).run u =
      .ok (code, u)) :
    ((Lower.lowerAt (Lower.lanesWith L) (n + 1) (p.typed c)).run t).run u =
      .ok (code.flatten ++ [.returnCall (Lower.index t.info.remap p.func)], u) := by
  rw [Lower.lowerAt]
  generalize Lower.lowerAt (Lower.lanesWith L) n = recI at *
  let h := Lower.lowerHooksOf recI
  let i := p.typed c
  have a : Lower.Control.lane.run h i = pure none := rfl
  have b : Lower.Methods.lane.run h i = pure none := rfl
  have d : Lower.Memory.lane.run h i = pure none := rfl
  have e : Lower.Simd.lane.run h i = pure none := rfl
  have f : (Lower.GC.lane L).run h i = pure none := rfl
  have g : Lower.Handlers.lane.run h i = pure none := rfl
  simp only [h, i, Site.typed] at a b d e f g
  simp only [Lower.lowerDescWith, Site.typed, Instr.desc, Lower.lanesWith,
    List.forIn_cons, List.forIn_nil, a, b, d, e, f, g, pure_bind]
  simp only [Lower.Calls.lane, Lower.Calls.lower?, Lower.Calls.owns, Instr.desc,
    Bool.not_false, Bool.true_and, ↓reduceIte, Lower.lowerHooksOf, Lower.Calls.lowerCall,
    Instr.hints, Lower.Calls.hint, Lower.Calls.checkCarrier, Lower.attachHintsLast,
    show Lower.Hints.isEmpty {} = true from rfl, Lower.liftE]
  simp only [ReaderT.run, StateT.run] at hm
  have cls : Lower.Calls.classifyTyped t (.mk (.get p.func) ⟨#[], p.funcLoc⟩ {}) =
      .direct p.func := rfl
  simp only [ReaderT.run, StateT.run, read, readThe, MonadReaderOf.read, ReaderT.read,
    bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure,
    Functor.map, StateT.map, cls, hm, Lower.Calls.callOp, List.append_nil]
  rw [Lower.Calls.tailOf_call (r := .returnCall _) rfl]

private theorem lowerArgs (L : Lower.GC.LEnv) (n : Nat) (t : Typing) (u : Lower.LState)
    (rs : List Read) (c : Nat) (hl : ∀ r ∈ rs, u.locals.lookup r.name.desc = some r.emitted) :
    ∃ code : List (List Target.TInstr),
      (typedArgs rs c).mapM (Lower.lowerAt (Lower.lanesWith L) (n + 1)) t u = .ok (code, u) ∧
      code.flatten = rs.map (fun r => .localGet (.id r.emitted)) := by
  induction rs generalizing c with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨code, rest, flat⟩ := ih (c + 1) (fun a ha => hl a (by simp [ha]))
    have first := Decompile.Param.lowerAt_get_local_ann (Lower.lanesWith L) n t u
      r.name ⟨#[c], r.loc⟩ r.emitted (hl r (by simp))
    simp only [ReaderT.run, StateT.run] at first
    refine ⟨[.localGet (.id r.emitted)] :: code, ?_, by simp [flat]⟩
    simp only [typedArgs, List.mapM_cons, bind, ReaderT.bind, StateT.bind, Except.bind,
      first, rest, pure, ReaderT.pure, StateT.pure, Except.pure]

private theorem lowers (L : Lower.GC.LEnv) (p : Site) (c : Nat) (t : Typing)
    (u : Lower.LState) (hl : ∀ r ∈ p.reads, u.locals.lookup r.name.desc = some r.emitted) :
    ((Lower.lowerWith (Lower.lanesWith L) (p.typed c)).run t).run u =
      .ok (p.text t.info, u) := by
  obtain ⟨n, hn⟩ : ∃ n, Lower.dispatchFuel = n + 1 + 1 := ⟨Lower.dispatchFuel - 2, rfl⟩
  obtain ⟨code, hm, flat⟩ := lowerArgs L n t u p.reads c hl
  rw [Lower.lowerWith, hn, lowerStep _ _ _ _ _ _ _ hm, flat]
  rfl

open Binary.MultiFnFrame.LocalReads

private theorem resolves (e : Resolve.Env) (us : Resolve.TypeUses)
    (rs : List Read) (f : Target.TIdx) (j : Silmaril.Wasm.FuncIdx)
    (locs : ∀ r ∈ rs, e.locals.resolve "local" (.id r.emitted) = .ok r.idx.toNat)
    (fn : e.funcs.resolve "function" f = .ok j.toNat) :
    Resolve.resolveBody e us (rs.map (fun r => .localGet (.id r.emitted)) ++ [.returnCall f]) =
      .ok (tailBody (rs.map Read.idx) j, us) := by
  unfold Resolve.resolveBody tailBody target
  induction rs with
  | nil =>
    simp [Resolve.instrs, Resolve.instr, Resolve.instr.lift, Resolve.plain, Resolve.plain.fn,
      fn, StateT.run, StateT.lift, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
  | cons r rs ih =>
    have rest := ih (fun a ha => locs a (by simp [ha]))
    have first := locs r (by simp)
    simp only [StateT.run] at rest
    simp [Resolve.instrs, Resolve.instr, Resolve.instr.lift, Resolve.plain, first, rest,
      StateT.run, StateT.lift, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

private theorem readTypes (a : List Target.BValType) (rs : List Read)
    (args : ∀ r ∈ rs, a[r.idx.toNat]? = some r.binaryType) :
    (rs.map Read.idx).mapM (fun i => a[i.toNat]?) = some (rs.map Read.binaryType) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have rest := ih (fun b hb => args b (by simp [hb]))
    simp [List.mapM_cons, args r (by simp), rest]

theorem expression (p : Site) (ret : Option Cell) (fr : List (String × String × Bool))
    (m : ModuleEnv) (s : State) (L : Lower.GC.LEnv) (info : TypeInfo) (u : Lower.LState)
    (e : Resolve.Env) (us : Resolve.TypeUses) (j : Silmaril.Wasm.FuncIdx)
    (prep : p.prepared ret m s) (names : p.names info u e j) :
    p.Compiles ret fr m s L info u e us j :=
  ⟨elaborates fr p ret m s prep, storeSize p ret s,
    lowers L p _ _ u names.1, resolves e us p.reads _ j names.2.1 names.2.2⟩

theorem checked (p : Site) (ret : Option Cell) (fr : List (String × String × Bool))
    (m : ModuleEnv) (s : State) (L : Lower.GC.LEnv) (info : TypeInfo) (u : Lower.LState)
    (e : Resolve.Env) (us : Resolve.TypeUses) (j : Silmaril.Wasm.FuncIdx)
    (prep : p.prepared ret m s) (names : p.names info u e j)
    (out : Target.Module) (cd : Bool) (k caller callee : Nat) (a : List Target.BValType)
    (decl : out.functions[k]? = some caller) (fn : out.funcTypes[j.toNat]? = some callee)
    (callerSig : (Validate.moduleCtx out cd).funcType? caller =
      some (a, ret.toList.map fun _ => .i32))
    (calleeSig : (Validate.moduleCtx out cd).funcType? callee =
      some (p.reads.map Read.binaryType, ret.toList.map fun _ => .i32))
    (inputs : a.all Validate.isNumVec)
    (args : ∀ r ∈ p.reads, a[r.idx.toNat]? = some r.binaryType)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    let xs := p.reads.map Read.idx
    p.Compiles ret fr m s L info u e us j ∧
      Validate.checkCode out (Validate.moduleCtx out cd) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Binary.Decode.Emits (Binary.expr (tailBody xs j)) (tailBytes xs j) ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Binary.Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) ∧
      (tailBytes xs j).length ≤ 6 * p.reads.length + 7 := by
  let xs := p.reads.map Read.idx
  obtain ⟨valid, grammar, bound⟩ := Validate.TailReads.checked_frame out cd k caller callee
    xs j _ _ _ decl fn callerSig calleeSig inputs (by cases ret <;> rfl)
    (readTypes a p.reads args) F
  exact ⟨expression p ret fr m s L info u e us j prep names, valid,
    (tail_expr xs j F).1, grammar, tail_read xs j, by simpa [xs] using bound⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeReads
