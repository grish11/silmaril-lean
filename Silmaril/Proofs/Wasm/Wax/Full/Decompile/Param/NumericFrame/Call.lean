module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Emit
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescent.Thms
public import Silmaril.Wasm.Wax.Full.Elab.Total.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Thms

@[expose] public section

/-! Located integer expressions and ordered arguments. The direct-call step visits the registered
lanes and checks each operand against its own parameter type. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

mutual
inductive Expr (F : Frame) (table : List Frame) : Wasm.IntType → Instr Loc → Code → Prop
  | get {t k} (x : Ident) l (hx : x.desc = Convert.localName k) (hk : F.slots[k]? = some t) :
      Expr F table t (.mk (.get x) l {}) [.localGet (.id (Convert.localName k))]
  | lit {t} (b : BitVec t.width) lo lop li lc :
      Expr F table t (kLitAt t b lo lop li lc) [.const (tconst t b)]
  | bin {t a b ca cb o} op l (hop : Convert.intBinOp o = some op.desc)
      (ha : Expr F table t a ca) (hb : Expr F table t b cb) :
      Expr F table t (.mk (.binOp op a b) l {}) (ca ++ cb ++ [.binOp (tnum t o)])
  | rot {t a b ca cb o} m l r (hop : Convert.intBinOp o = none) (hm : m.desc = rotName o)
      (ha : Expr F table t a ca) (hb : Expr F table t b cb) :
      Expr F table t (.mk (.call (.mk (.structGet a m) r {}) [b]) l {}) (ca ++ cb ++ [.binOp (tnum t o)])
  | call {j G is code} f l r (hf : f.desc = Convert.funcName j) (hg : table[j]? = some G)
      (hs : Args F table (G.params G.result) is code) :
      Expr F table G.result (.mk (.call (.mk (.get f) r {}) is) l {}) (code ++ [tcall j])

inductive Args (F : Frame) (table : List Frame) : List Wasm.IntType → List (Instr Loc) → Code → Prop
  | nil : Args F table [] [] []
  | cons {t ts i is a b} (h : Expr F table t i a) (hs : Args F table ts is b) :
      Args F table (t :: ts) (i :: is) (a ++ b)
end

variable {F : Frame} {table : List Frame}

theorem Expr.arg {t i code} (h : Expr F table t i code) : KCallArg i.desc := by
  cases h
  case lit => exact shaped_kcallArg (n0 := 0) (.lit _ _ _ _ _)
  all_goals simp [KCallArg, Instr.desc]

theorem Args.length {ts is code} (h : Args F table ts is code) : ts.length = is.length := by
  induction ts generalizing is code with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | cons _ hs => exact congrArg Nat.succ (ih hs)

abbrev Refs := List (String × String × Bool)

private def direct (f : Ident) (r : Loc) (is : List (Instr Loc)) (l : Loc) : Instr Loc :=
  .mk (.call (.mk (.get f) r {}) is) l {}

theorem args_cons (h : Hooks) (env : ModuleEnv) (l : Loc) {ts : List Wasm.IntType}
    {is : List (Instr Loc)} (len : ts.length = is.length) {t i s u v ti tis}
    (ha : ((h.elabChecked (kVal t) i).run env).run s = .ok (ti, u))
    (hn : ∀ x y, i.desc ≠ .labelled x y)
    (hb : ((Calls.elabArgs h l (ts.map vt) is).run env).run u = .ok (tis, v)) :
    ((Calls.elabArgs h l ((t :: ts).map vt) (i :: is)).run env).run s = .ok (ti :: tis, v) := by
  have hr := resolveValType_int i.info t env s
  simp only [Calls.elabArgs, List.map_cons, List.length_cons, List.length_map, len,
    beq_self_eq_true, ↓reduceIte, List.zip_cons_cons, List.mapM_cons] at hb ⊢
  obtain ⟨d, p, hints⟩ := i
  simp only [Instr.desc] at hn
  simp only [ReaderT.run, StateT.run, Instr.info] at hr ha hb
  simp only [Instr.info, vt, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run,
    hr, ha, pure, ReaderT.pure, StateT.pure, Except.pure]
  erw [hb]

private theorem lanes_decline_call (h : Hooks) (f : Ident)
    (cinfo : Loc) (is : List (Instr Loc)) (info : Loc)
    (env : ModuleEnv) (s : State) :
    ∀ l ∈ [Control.lane, Methods.lane, Memory.lane, Simd.lane, GC.lane false,
      Handlers.laneWith (customDescriptors := false)],
      ((l.run h (direct f cinfo is info)).run env).run s = .ok (none, s) := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem elabCall_direct (E : Calls.Env) (h : Hooks) (f : Ident) (cinfo : Loc)
    (is : List (Instr Loc)) (info : Loc)  (env : ModuleEnv) (s s2 : State)
    (F : Frame) (tis : List TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (signature F))
    (hargs : ((Calls.elabArgs h info (signature F).params is).run env).run s = .ok (tis, s2)) :
    ((Calls.elabCall E h (direct f cinfo is info) (.mk (.get f) cinfo {})
        is).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ {}) tis) ⟨#[s2.store.nodes.size], info⟩
          {}, { s2 with store := (s2.store.make (.valtype (kVal F.result))).2 }) := by
  have hr := fun l s => resolveValType_int l F.result env s
  simp only [ReaderT.run, StateT.run] at hr hargs
  have hcls : Calls.classify ⟨fun x => (s.locals.lookup x).isSome,
      fun x => (env.functions.lookup x).isSome, fun x => (E.tables.lookup x).map (·.elem)⟩
      (.mk (.get f) cinfo {} : Instr Loc) = .direct f := by
    simp [Calls.classify, hloc, hsig, Instr.desc]
  simp only [direct, Calls.elabCall, Calls.scope, Calls.resultCells, hcls,
    Calls.checkTargets, hsig, Instr.hints, Instr.desc, Instr.info, Option.bind, fresh,
    modifyGet, MonadStateOf.modifyGet, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
    MonadStateOf.get, StateT.get, read, readThe, MonadReaderOf.read, MonadReader.read, liftM,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, ReaderT.run, StateT.run, hargs]
  simp only [signature, vt, List.mapM_cons, List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hr,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, Store.make]

private theorem callsLane_run (fr : List (String × String × Bool)) (h : Hooks) (f : Ident) (cinfo : Loc)
    (is : List (Instr Loc)) (info : Loc)  (env : ModuleEnv) (s : State)
    (r : TypedInstr × State)
    (hE : ∀ E : Calls.Env, ((Calls.elabCall E h (direct f cinfo is info)
      (.mk (.get f) cinfo {}) is).run env).run s = .ok r) :
    (((Calls.laneWith fr).run h (direct f cinfo is info)).run env).run s =
      .ok (some r.1, r.2) := by
  simp only [ReaderT.run, StateT.run, direct] at hE
  simp only [Calls.laneWith, Calls.elab?, Calls.ownsCallee, direct, Instr.desc, ↓reduceIte,
    bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
    MonadReader.read, ReaderT.read, pure, StateT.pure, Except.pure, ReaderT.run,
    StateT.run, Functor.map, StateT.map]
  rw [hE]

theorem direct_step (fr : Refs)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (f : Ident) (cinfo : Loc) (is : List (Instr Loc)) (info : Loc)
    (env : ModuleEnv) (s s2 : State) (F : Frame) (tis : List TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (signature F))
    (hargs : ((Calls.elabArgs (hooksOf (configWith fr false) ei ec) info
      (signature F).params is).run env).run s = .ok (tis, s2)) :
    ((elabDescWith (configWith fr false) ei ec (.mk (.call (.mk (.get f) cinfo {}) is) info {})).run
        env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ {}) tis)
          ⟨#[s2.store.nodes.size], info⟩ {},
        { s2 with store := (s2.store.make (.valtype (kVal F.result))).2 }) := by
  have hcfg : (configWith fr false).lanes = [Control.lane, Methods.lane, Memory.lane, Simd.lane,
      GC.lane false, Handlers.laneWith (customDescriptors := false), Calls.laneWith fr] := rfl
  generalize hh : hooksOf (configWith fr false) ei ec = h at hargs
  have hdec := lanes_decline_call h f cinfo is info env s
  have hlane := callsLane_run fr h f cinfo is info env s _ (fun E =>
    elabCall_direct E h f cinfo is info env s s2 F tis hloc hsig hargs)
  have h1 := hdec Control.lane (by simp)
  have h2 := hdec Methods.lane (by simp)
  have h3 := hdec Memory.lane (by simp)
  have h4 := hdec Simd.lane (by simp)
  have h5 := hdec (GC.lane false) (by simp)
  have h6 := hdec (Handlers.laneWith (customDescriptors := false)) (by simp)
  simp only [ReaderT.run, StateT.run, direct] at h1 h2 h3 h4 h5 h6 hlane
  simp only [elabDescWith, Instr.desc, hcfg, hh, List.forIn_cons,
    List.forIn_nil, bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run,
    h1, h2, h3, h4, h5, h6, hlane, pure, ReaderT.pure, StateT.pure, Except.pure]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
