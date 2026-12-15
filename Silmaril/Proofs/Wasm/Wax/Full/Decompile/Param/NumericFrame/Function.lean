module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Stmts

public section

/-! Settle the final result against the return cell, then lower declarations, assignments and the
result using the same final store. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

variable {F : Frame} {table : List Frame} {env : ModuleEnv} {ds js : List (Instr Loc)} {body : Code}

private theorem fold_cells {os : List TypedInstr} (h : ∀ i ∈ os, i.info.cells = #[]) (a : Array Cell) :
    os.foldl (fun st j => st ++ j.info.cells) a = a := by
  induction os with
  | nil => rfl
  | cons o os ih => rw [List.forall_mem_cons] at h; simp [h.1, ih h.2]

private theorem sequence (hd : Decls (F.params F.result).length F.locals ds) (h : Stmts F table js body)
    (fr : Refs) (sig : Signatures table env)
    (s : State) (hs : Slots (F.params F.result) s) (tr) :
    ∃ os ti q c, ((seqWith (elabWith (configWith fr false)) (ds ++ js) tr).run env).run s =
        .ok ((ds.map typedDeclAt ++ (os ++ [ti]), #[c], true), q) ∧
      ti.info.cells = #[c] ∧ q.labels = s.labels ∧ Region s.store q.store c (kVal F.result) ∧
      ∀ T, Models q.store T.store → T.store.get c = .valtype (kVal F.result) →
        Emits F T (os ++ [ti]) body := by
  obtain ⟨p, e, hp, ex, hl⟩ := hd.run env (configWith fr false) _ { s with reachable := true } rfl
    ⟨hs.desc, hs.init, hs.noFn, hs.lookup⟩
  obtain ⟨os, ti, q, c, eq, ho, hc, hq, r, lo⟩ := h.run fr sig p hp
  have er := seqWith_run _ tr env _ s _ _ (run_append _ _ _ _ _ _ _ e eq)
  simp only [List.foldl_append, foldl_decls, fold_cells ho, List.foldl_cons, List.foldl_nil, hc,
    Array.empty_append] at er
  exact ⟨os, ti, _, c, er, hc, hq.trans hl, r.before ex, lo⟩

private theorem finish (hd : Decls (F.params F.result).length F.locals ds) (h : Stmts F table js body)
    (fr : Refs) (sig : Signatures table env)
    (s : State) (hs : Slots (F.params F.result) s) (loc : Loc) (rc : Cell)
    (hrc : s.store.get rc = .valtype (kVal F.result)) :
    ∃ os q, ((elabFuncWithBody (configWith fr false) [vt F.result] (ds ++ js) loc none #[rc]).run env).run s =
      .ok (ds.map typedDeclAt ++ os, q) ∧ ∀ info, Emits F ⟨q.store, info⟩ os body := by
  let L : LabelInfo := ⟨none, some #[rc], [], false⟩
  obtain ⟨os, ti, q, v, hseq, hc, hlab, reg, lo⟩ := sequence hd h fr sig
    { s with labels := L :: s.labels } ⟨hs.desc, hs.init, hs.noFn, hs.lookup⟩
    (some (kVal F.result, elabCheckedWith (configWith fr false)))
  have hr' := ((models_self reg.desc).back reg.ext).keep hs.desc hrc
  obtain ⟨reg', hv, hm⟩ := reg.settle
  have low (info) : Emits F ⟨settle q.store v (kVal F.result), info⟩ (os ++ [ti]) body :=
    lo _ (hm _ (models_self reg'.desc)) hv
  have hret (b) : retagLastBlock (ds.map typedDeclAt ++ (os ++ [ti])) #[v] b #[rc] = false := by
    simp [retagLastBlock, divergentInferredBlock, hc]
  simp only [elabFuncWithBody, withLabel, mkHooks, hooksOf, vt]
  have hres := resolveValType_int loc F.result env s
  simp only [ReaderT.run, StateT.run] at hres hseq
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, Functor.map, StateT.map, hres,
    get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, pure,
    Except.pure, Option.map, ReaderT.run, StateT.run]
  rw [hseq]
  simp only [hlab, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind, StateT.modifyGet,
    List.tail_cons, ReaderT.pure, ReaderT.bind, hret, Bool.false_eq_true, ↓reduceIte,
    Array.size_singleton, List.length_singleton, beq_self_eq_true]
  let hooks := hooksOf (configWith fr false) (elabWith (configWith fr false))
    (elabCheckedWith (configWith fr false))
  by_cases fixed : q.store.get v = .valtype (kVal F.result)
  · have he := checkValues_num hooks loc v rc env { q with locals := s.locals, labels := s.labels }
      _ none none (numeric F.result) hr' fixed
    simp only [ReaderT.run, StateT.run, hooks, hooksOf, Option.map] at he
    rw [he]
    simp only [settle, fixed, ↓reduceIte] at low
    exact ⟨_, _, rfl, low⟩
  · have he := checkValues_flex hooks loc v rc _ (numeric F.result) env
      { q with locals := s.locals, labels := s.labels } hr' (reg.typ.resolve_left fixed)
    simp only [ReaderT.run, StateT.run, hooks, hooksOf, Option.map] at he
    rw [he]
    simp only [settle, fixed, ↓reduceIte] at low
    exact ⟨_, _, rfl, low⟩

private theorem function (hd : Decls (F.params F.result).length F.locals ds) (h : Stmts F table js body)
    (fr : Refs) (sig : Signatures table env)
    {ps} (hp : At true 0 (F.params F.result) ps) (loc : Loc) :
    ∃ os store, Elab.run env (elabFuncWith (configWith fr false) (ps.map (·.desc))
      [vt F.result] (ds ++ js) loc none) = .ok (ds.map typedDeclAt ++ os, store) ∧
      ∀ info, Emits F ⟨store, info⟩ os body := by
  obtain ⟨s, ep, hs⟩ := hp.init env
  let c := s.store.nodes.size
  let p := (s.store.make (.valtype (kVal F.result))).2
  let s' := { s with store := p, returns := #[c] }
  have r := region_make hs.desc (kVal F.result)
  have hs' := hs.transfer r.desc r.ext
  obtain ⟨os, q, eq, low⟩ := finish hd h fr sig s' ⟨hs'.desc, hs'.init, hs'.noFn, hs'.lookup⟩
    loc c (fresh_get _ _)
  refine ⟨os, q.store, ?_, low⟩
  have hr := resolveValType_int loc F.result env s
  simp only [bindParams, ReaderT.run, StateT.run] at ep
  simp only [ReaderT.run, StateT.run] at eq hr
  simp only [Elab.run, elabFuncWith, withScope, bind, ReaderT.bind, StateT.bind, Except.bind,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift,
    pure, Except.pure, ReaderT.run, StateT.run]
  erw [ep]
  simp only [vt, List.mapM_cons, List.mapM_nil, bind, ReaderT.bind, StateT.bind, Except.bind, hr,
    fresh, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, monadLift,
    MonadLift.monadLift, pure, ReaderT.pure, StateT.pure, Except.pure]
  erw [eq]
  rfl

theorem lowersAt (C : Lower.FieldCtx) (L : FnAt) (fr : Refs)
    (cfg : C.cfg = configWith fr false) (lanes : C.lanes = Lower.lanesWith {})
    (rem : ∀ x, C.info.remap x = x) (sig : Signatures table C.env0)
    (hp : At true 0 (F.params F.result) L.params) (eq : L.body = ds ++ js)
    (hd : Decls (F.params F.result).length F.locals ds) (h : Stmts F table js body) :
    Lowers F L C body := by
  unfold Lowers
  rw [cfg, lanes]
  obtain ⟨os, S, hel, low⟩ := function hd h fr sig hp L.field
  let T : Typing := ⟨S, { C.info with sideRemap := fun _ _ => none }⟩
  obtain ⟨hs, h0⟩ := hp.entry
  obtain ⟨as, q, he, ha, hn, hq⟩ := hd.lower T {} _ hs
  have ready : Ready F T q :=
    ⟨fun i => hn.used i.val (by simpa [Frame.slots] using i.isLt), rem⟩
  obtain ⟨bs, ee, hb⟩ := low T.info {} q ready
  refine ⟨_, S, as ++ bs, q, ?_, mapM_append_ok _ _ _ T _ _ _ _ _ he ee, ?_, ?_⟩
  · rw [eq]; exact hel
  · simp [ha, hb]
  · simpa [h0] using hq

theorem lowers (name : String) (A B : TyAt) (L : FnAt) (hp : At true 0 (F.params F.result) L.params)
    (eq : L.body = ds ++ js) (hd : Decls (F.params F.result).length F.locals ds)
    (h : Stmts F [F] js body) : Lowers F L (contextAt F name A B L) body := by
  apply lowersAt _ _ (Lower.funcRefsOf (moduleAt F name A B L) false) rfl rfl
    (remap F name A B L) _ hp eq hd h
  intro j G hj
  cases j <;> simp [contextAt, envAt] at *
  subst G; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
