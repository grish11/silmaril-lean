module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Entry

@[expose] public section

/-! An assignment checks its operand at the width of its target. Only the final expression
contributes a cell to the result stack. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

variable {F : Frame} {table : List Frame} {env : ModuleEnv} {t : Wasm.IntType}

private theorem Expr.clean {i code} (h : Expr F table t i code) :
    (holeEvents i).filter (·.1) = [] := by
  refine Expr.rec (motive_1 := fun _ i _ _ => (holeEvents i).filter (·.1) = [])
    (motive_2 := fun _ is _ _ => (is.flatMap holeEvents).filter (·.1) = [])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
  · intros; exact holeEvents_shaped (n0 := 0) (.lit _ _ _ _ _)
  · intros; rw [holeEvents_eq]
    simp_all [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append]
  · intro t a b ca cb o m l r _ _ _ _ ha hb
    have hm : holeEvents (.mk (.structGet a m) r {}) = holeEvents a ++ [(false, r)] := by
      rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append, hm, ha, hb]
  · intro _ _ is code f l r _ _ _ hs
    have hg : holeEvents (.mk (.get f) r {}) = [(false, r)] := by
      rw [holeEvents_eq]; simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, List.filter_append, hg, hs]
  · rfl
  · intros; simp_all [List.filter_append]

private theorem valueStep {i code} (h : Expr F table t i code) {cfg s ti p}
    (he : ((elabWith cfg i).run env).run (reset s) = .ok (ti, { reset s with store := p })) :
    Step (elabWith cfg) env i s ti { reset s with store := p } := by
  refine ⟨h.clean, ?_, ?_, ?_, ?_, he, rfl, rfl⟩
  all_goals cases h
  all_goals first
    | (intro; rfl)
    | rfl
    | (cases t <;> simp only [kLitAt, litCoreAt] <;> split <;> first | (intro; rfl) | rfl)

def typedPut (x : Ident) (info : Loc) (ti : TypedInstr) : TypedInstr :=
  .mk (.set x none ti) (annot #[] info) {}

private theorem setRun (fr : Refs) (x : Ident) (info : Loc) (v : Instr Loc) (s : State)
    (l : LocalInfo) (hl : s.locals.lookup x.desc = some l) (hlt : s.store.get l.cell = .valtype (kVal t))
    (hu : s.uninit = []) (ti : TypedInstr) (st' : Store) (c : Nat)
    (hrun : ((elabCheckedAt (configWith fr false) (dispatchFuel - 1) (kVal t) v).run env).run s =
      .ok (ti, { s with store := st' }))
    (hcl : ti.info.cells = #[c]) (hvc : st'.get c = .valtype (kVal t)) :
    ((elabWith (configWith fr false) (.mk (.set x none v) info {})).run env).run s =
      .ok (typedPut x info ti, { s with store := st' }) := by
  change ((elabAt (configWith fr false) ((dispatchFuel - 1)+1) _).run env).run s = _
  have hres : ∀ σ : State, σ.locals = s.locals →
      resolveVariable x env σ = .ok (.local_ l, σ) := by
    intro σ hσ
    simp only [resolveVariable, bind, ReaderT.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, hσ, hl, pure,
      ReaderT.pure, StateT.pure, Except.pure]
  simp only [ReaderT.run, StateT.run] at hrun ⊢
  rw [elabAt_succ]
  unfold elabDescWith
  dsimp only [Instr.desc, Instr.info, Instr.hints]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [hres s rfl]
  simp only [getT, get, getThe, MonadStateOf.get, StateT.get, pure, ReaderT.pure, StateT.pure,
    Except.pure, hlt, liftM, monadLift, MonadLift.monadLift, bind, ReaderT.bind, StateT.bind,
    Except.bind, Option.isNone_none, ite_true, hooksOf]
  rw [hrun]
  simp only [one, hcl]
  simp only [pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [hres { s with store := st' } rfl]
  simp only [ReaderT.bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, monadLift, MonadLift.monadLift, bind, pure, Except.pure]
  have hcw := fun h loc => checkWith_num h loc c env
    { s with store := st', uninit := s.uninit.erase l.cell } _ none
    (numeric t) hvc
  simp only [ReaderT.run, StateT.run] at hcw
  rw [hcw, hu]
  rfl

private theorem emitPut {T : Typing} {ti a k} (x : Ident) (info : Loc)
    (hx : x.desc = Convert.localName k) (hk : k < F.slots.length) (ht : Emit F T ti a) :
    Emit F T (typedPut x info ti) (a ++ [.localSet (.id (Convert.localName k))]) := by
  intro L st hr
  have hrv := ht L st hr
  have hw := hr.1 ⟨k, hk⟩
  simp only at hw
  simp only [ReaderT.run, StateT.run] at hrv ⊢
  rw [Lower.Total.lowerWith_lanesWith_unfold]
  unfold Lower.lowerDescWith
  simp only [typedPut, Instr.desc, Instr.hints, bind, ReaderT.bind, StateT.bind, Except.bind,
    read, readThe, MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, hrv, hx, hw]
  simp [Lower.liftE, Lower.attachHintsLast, Lower.Hints.isEmpty, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem Region.before {a p q c u} (h : Region p q c u) (e : Ext a p) : Region a q c u :=
  ⟨h.desc, trans e h.ext, h.lt, e.1.trans h.fresh, h.typ⟩

theorem Stmts.run {is body} (h : Stmts F table is body) (fr : Refs)
    (sig : Signatures table env)
    (s : State) (hs : Slots F.slots s) :
    ∃ os ti q c, Run (elabWith (configWith fr false)) env is s (os ++ [ti]) q ∧
      (∀ j ∈ os, j.info.cells = #[]) ∧ ti.info.cells = #[c] ∧ q.labels = s.labels ∧
      Region s.store q.store c (kVal F.result) ∧
      ∀ T, Models q.store T.store → T.store.get c = .valtype (kVal F.result) →
        Emits F T (os ++ [ti]) body := by
  induction h generalizing s with
  | last hx =>
    obtain ⟨p, ti, c, e, hc, r, _, low⟩ := (hx.run fr sig dispatchFuel).1 _ hs.reset
    refine ⟨[], ti, _, c, ⟨_, _, [], rfl, valueStep hx e, rfl, rfl⟩, by simp, hc, rfl, r, ?_⟩
    intro T m v
    simpa using emits_cons (low T m v) emits_nil
  | @put t k i a is b x l hx hk hv ht ih =>
    obtain ⟨z, hz, hh⟩ := hs.lookup k t hk
    obtain ⟨p, ti, c, e, hc, r, fixed, low⟩ := (hv.run fr sig (dispatchFuel - 1)).2 _ hs.reset
    let u := { reset s with store := p }
    have run := setRun fr x l i (reset s) z (hx ▸ hz) hh hs.init ti p c e hc (fixed rfl)
    have hd : Step (elabWith (configWith fr false)) env (.mk (.set x none i) l {}) s
        (typedPut x l ti) u := by
      refine ⟨?_, fun _ => rfl, rfl, rfl, rfl, run, rfl, rfl⟩
      rw [holeEvents_eq]
      simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children, hv.clean]
    obtain ⟨os, v, q, d, eq, ho, hv', hl, reg, lo⟩ := ih u (hs.reset.transfer r.desc r.ext)
    refine ⟨typedPut x l ti :: os, v, q, d, ⟨_, _, _, rfl, hd, eq⟩, ?_, hv', hl, reg.before r.ext, ?_⟩
    · rw [List.forall_mem_cons]; exact ⟨rfl, ho⟩
    · intro T m val
      have mu := m.back reg.ext
      exact emits_cons (emitPut x l hx (List.getElem?_eq_some_iff.mp hk).1
        (low T mu (mu.keep r.desc (fixed rfl)))) (lo T m val)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
