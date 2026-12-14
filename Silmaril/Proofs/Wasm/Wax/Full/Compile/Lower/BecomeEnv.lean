module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeEnv.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.BecomeReads.Thms
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElab.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeEnv

open Silmaril.Wasm.Wax.Full Elab Lower Lower.BecomeEnv Lower.BecomeReads

-- The type prefix contributes a pure step on each of the declaration passes.
private theorem scan {α β σ : Type} (step : σ → α → σ) (xs : List α)
    (f : α → β) (ys : List β) (s : σ) (k : β → σ → Except String (ForInStep σ))
    (h : ∀ a b, k (f a) b = .ok (.yield (step b a))) :
    forIn (xs.map f ++ ys) s k = forIn ys (xs.foldl step s) k := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [List.forIn_cons, h, bind, Except.bind, ih]

private theorem ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    (Except.ok a >>= f) = f a := rfl

private theorem keep {α β : Type} (xs : List α) (b : β) :
    xs.foldl (fun z _ => z) b = b := by
  induction xs <;> simp_all only [List.foldl_nil, List.foldl_cons]

private theorem collectFunctions (fs : List Decl) (b : List (String × SubType) × ModuleEnv) :
    fs.foldl (fun z d => (z.1, {z.2 with functions := z.2.functions ++
      [(d.id.desc, sigOf d.sig.source)]})) b =
      (b.1, {b.2 with functions := b.2.functions ++ fs.map (fun d => (d.name, sigOf d.sig.source))}) := by
  induction fs generalizing b with
  | nil => simp
  | cons a fs ih => simp [ih, Decl.name]

private theorem collect (ts : List Signature) (fs : List Decl) :
    ∃ types m, collectEnv (fields ts fs) = .ok (types, m) ∧
      m.functions = fs.map (fun d => (d.name, sigOf d.sig.source)) := by
  let addType (z : List (String × SubType) × ModuleEnv) (t : Signature) :=
    (z.1 ++ [(t.name, ⟨.func t.source, none, true, none, none⟩)], z.2)
  simp only [collectEnv, fields]
  rw [scan addType]
  swap
  · intros; rfl
  simp only [List.forIn_map, Decl.field, pure_bind, List.forIn_pure_yield_eq_foldl]
  rw [scan (fun z _ => z)]
  swap
  · intros; rfl
  simp only [Prod.mk.eta, keep, List.forIn_map, Decl.field, List.forIn_nil,
    funcSigOf, ok_bind, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, pure_bind,
    List.forIn_pure_yield_eq_foldl]
  have env (xs : List Signature) (b : List (String × SubType) × ModuleEnv) :
      (xs.foldl addType b).2 = b.2 := by
    induction xs generalizing b with
    | nil => rfl
    | cons a xs ih => rw [List.foldl_cons, ih]
  simp only [collectFunctions, env, List.nil_append]
  -- Synthesizing the default string type cannot change the function table.
  split <;> simp only [← apply_ite, List.forIn_pure_yield_eq_foldl, pure_bind] <;>
    exact ⟨_, _, rfl, rfl⟩

private theorem spaces_run (ts : List Signature) (fs : List Decl) (r : String → String)
    (body : Decl → List Target.TInstr) :
    Resolve.spaces (textFields ts fs r body) = .ok (spaces ts fs) := by
  let types (e : Resolve.Env) (t : Signature) := { e with types := e.types.push (some t.name) }
  let funcs (e : Resolve.Env) (d : Decl) := { e with funcs := e.funcs.push (some d.name) }
  have hts (xs : List Signature) (e : Resolve.Env) :
      xs.foldl types e = {e with types := e.types ++ (xs.map (some ∘ Signature.name)).toArray} := by
    induction xs generalizing e with
    | nil => simp
    | cons a xs ih => rw [List.foldl_cons, ih]; simp [types, ← Array.append_singleton]
  have hfs (xs : List Decl) (e : Resolve.Env) :
      xs.foldl funcs e = {e with funcs := e.funcs ++ (xs.map (some ∘ Decl.name)).toArray} := by
    induction xs generalizing e with
    | nil => simp
    | cons a xs ih => rw [List.foldl_cons, ih]; simp [funcs, ← Array.append_singleton]
  simp only [Resolve.spaces, textFields]
  rw [scan types]
  swap
  · intro a b
    simp [Signature.text, Resolve.fieldImports, types, List.forIn_nil]
    rfl
  simp only [List.forIn_map, Resolve.fieldImports, List.forIn_nil, pure_bind,
    List.forIn_pure_yield_eq_foldl]
  change Except.ok (fs.foldl funcs (ts.foldl types {})) = _
  simp [hfs, hts, spaces]

private theorem slot (ls : List String) (nd : ls.Nodup) (i : Nat) (nm what : String)
    (hi : ls[i]? = some nm) :
    Resolve.Space.resolve (ls.map some).toArray what (.id nm) = .ok i := by
  apply (Resolve.StructMember.resolve_iff ..).2
  intro k
  simp only [List.getElem?_toArray, List.getElem?_map]
  constructor
  · intro h
    have hk : ls[k]? = some nm := by cases eq : ls[k]? <;> simp_all
    obtain ⟨h₁, k1⟩ := List.getElem?_eq_some_iff.mp hk
    obtain ⟨h₂, i1⟩ := List.getElem?_eq_some_iff.mp hi
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp nd)
      (show ls.get ⟨k, h₁⟩ = ls.get ⟨i, h₂⟩ from k1.trans i1.symm))
  · rintro rfl; simp [hi]

private theorem typeField (r : String → String) (t : Signature) :
    (Target.Text.ModuleField.types <$> recType r t.decl) = .ok (t.text r) := by
  rfl

private theorem funcType_run (t : Signature) (r : String → String) (e : Resolve.Env) :
    Resolve.funcType e (Lower.funcType r t.source) = .ok t.bin := by
  have go (a : Param) : Resolve.valType e (Lower.valType r a.ty.typ) = .ok a.bin := by
    cases a with | mk n w => cases w <;> rfl
  simp only [Resolve.funcType, Lower.funcType, Signature.source, List.map_map,
    List.mapM_toArray, List.mapM_map, Function.comp_def, go, ok_bind]
  have h32 : Resolve.valType e (Lower.valType r .i32) = .ok .i32 := rfl
  cases hr : t.hasResult <;> simp [Signature.bin, hr, h32]
  rfl

private abbrev Acc := List Target.BRecType × List (Nat × Target.BFuncType) ×
  List (Nat × Target.BFuncType) × Nat

private def addGroup (z : Acc) (t : Signature) : Acc :=
  let (gs, known, eligible, n) := z
  (gs ++ [t.group], known ++ [(n, t.bin)], eligible ++ [(n, t.bin)], n + 1)

private theorem groups_fold (ts : List Signature) (gs : List Target.BRecType)
    (xs : List (Nat × Target.BFuncType)) (n : Nat) :
    ts.foldl addGroup (gs, xs, xs, n) =
      (gs ++ ts.map Signature.group, xs ++ table ts n, xs ++ table ts n, n + ts.length) := by
  induction ts generalizing gs xs n with
  | nil => simp [table]
  | cons t ts ih => simp [addGroup, ih, table, Nat.add_comm, Nat.add_left_comm]

private theorem explicit_run (ts : List Signature) (fs : List Decl) (r : String → String)
    (body : Decl → List Target.TInstr) (e : Resolve.Env) :
    Resolve.explicitTypes e (textFields ts fs r body) =
      .ok (ts.map Signature.group, table ts, table ts) := by
  simp only [Resolve.explicitTypes, textFields]
  rw [scan addGroup]
  swap
  · intro a b
    simp [Signature.text, Resolve.explicitTypes.subType, funcType_run, addGroup,
      Signature.group, ok_bind]
    rfl
  simp only [List.forIn_map, List.forIn_pure_yield_eq_foldl, Prod.mk.eta, keep,
    groups_fold, pure_bind, List.nil_append]
  rfl

private theorem findType (ts : List Signature) (base i : Nat) (t : Signature)
    (hi : ts[i]? = some t) :
    (table ts base).find? (·.1 == base + i) = some (base + i, t.bin) := by
  induction ts generalizing base i with
  | nil => simp at hi
  | cons a ts ih =>
    cases i with
    | zero => simp at hi; simp [table, hi]
    | succ i =>
      have next := ih (base + 1) i (by simpa using hi)
      have eq : base + 1 + i = base + (i + 1) := by omega
      rw [eq] at next
      simpa [table] using next

-- Erasing names preserves the position and parameter widths of every singleton group.
private theorem sigAt (ts : List Signature) (fs : List Decl) (cd : Bool) (n : Nat)
    (t : Signature) (hi : ts[n]? = some t) :
    (Validate.moduleCtx (sections ts fs) cd).funcType? n =
      some (t.ps.map Param.bin, t.ret.toList.map fun _ => .i32) := by
  let sub (a : Signature) : Target.BSubType :=
    { typ := .func a.bin, supertype := none, final := true }
  have gr (a : Signature) : (Validate.eraseRec a.group).toList.map Prod.snd = [sub a] := by
    simp [Validate.eraseRec, Signature.group, Validate.eraseSub, Signature.bin, sub, Function.comp_def]
  have flat (xs : List Signature) :
      ((xs.map Signature.group).map Validate.eraseRec).flatMap (fun a => a.toList.map Prod.snd) =
        xs.map sub := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.flatMap_cons, gr, ih, List.singleton_append]
  simp only [Validate.Ctx.funcType?, Validate.moduleCtx, Validate.TypeEnv.ofGroups, sections,
    flat, List.getElem?_toArray, List.getElem?_map, hi, Option.map_some, sub]
  cases hr : t.hasResult <;> simp [Validate.sigOf, Signature.bin, Signature.ret, hr, Function.comp_def]

-- Resolve the name first. The inline signature is checked only at that slot.
private theorem useType_run (ts : List Signature) (fs : List Decl) (R : Reuse)
    (d : Decl) (st : Resolve.TypeUses) (names : (ts.map Signature.name).Nodup)
    (pos : ts[d.slot]? = some d.sig) (plain : d.sig.name.startsWith "<func:" = false) :
    (Resolve.typeUse (scope ts fs) (d.useType R.remap)).run st = .ok (d.slot, st) := by
  have name := slot _ names d.slot d.sig.name "type" (by simp [pos])
  have indexEq : index R.remap d.sig.id = .id d.sig.name := by
    change d.sig.id.desc.startsWith "<func:" = false at plain
    simp only [index, Reuse.remap, plain, Bool.false_eq_true, ↓reduceIte, Signature.name]
  have ty : (scope ts fs).types.resolve "type" (index R.remap d.sig.id) = .ok d.slot := by
    simpa only [indexEq, scope, spaces, List.map_map] using name
  have ft : (scope ts fs).funcTypes.find? (·.1 == d.slot) = some (d.slot, d.sig.bin) := by
    simpa [scope] using findType ts 0 d.slot d.sig pos
  simp [Resolve.typeUse, Decl.useType, ty, funcType_run, ft, StateT.run, Resolve.typeUse.liftM,
    StateT.lift, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]

private theorem decls_run (ts : List Signature) (fs : List Decl) (R : Reuse)
    (body : Decl → List Target.TInstr) (st : Resolve.TypeUses)
    (names : (ts.map Signature.name).Nodup)
    (slots : ∀ d ∈ fs, ts[d.slot]? = some d.sig ∧ d.sig.name.startsWith "<func:" = false) :
    (Resolve.resolveDecls (scope ts fs) (Resolve.funcDecls (textFields ts fs R.remap body))).run st =
      .ok (fs.map Decl.slot, st) := by
  have go (ds : List Decl) (h : ∀ d ∈ ds, d ∈ fs) :
      ((ds.map (·.useType R.remap)).mapM (Resolve.typeUse (scope ts fs))).run st =
        .ok (ds.map Decl.slot, st) := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      obtain ⟨pos, plain⟩ := slots d (h d (by simp))
      have first := useType_run ts fs R d st names pos plain
      have rest := ih (fun a ha => h a (by simp [ha]))
      simp only [StateT.run] at first rest
      simp only [List.map_cons, List.mapM_cons, StateT.run, bind, StateT.bind, Except.bind,
        first, rest, pure, StateT.pure, Except.pure]
  simpa [Resolve.resolveDecls, Resolve.funcDecls, textFields, Signature.text, Function.comp_def]
    using go fs (fun _ h => h)

private def addParam (s : State) (a : Param) : State :=
  { s with store := (s.store.make (.valtype a.ty)).2,
           locals := (a.name, ⟨s.store.nodes.size, a.id.loc⟩) :: s.locals }

private def start (ps : List Param) : State := ps.foldl addParam {}

private def finish (t : Signature) : State :=
  let s := start t.ps
  if t.hasResult then
    { s with store := (s.store.make (.valtype Elab.i32)).2, returns := #[s.store.nodes.size] }
  else { s with returns := #[] }

private theorem numeric (loc : Loc) (m : ModuleEnv) (s : State) (w : Silmaril.Wasm.IntType) :
    let v := match w with | .i32 => Elab.i32 | .i64 => Elab.i64
    resolveValType loc v.typ m s = .ok (v, s) := by
  cases w <;> simp [resolveValType, resolveValType.go, Elab.i32, Elab.i64,
    read, readThe, MonadReaderOf.read, MonadReader.read, ReaderT.read,
    bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

private theorem enter_run (m : ModuleEnv) (loc : Loc) (t : Signature) :
    enter t loc m {} = .ok ((), finish t) := by
  let step (a : Param) (_ : PUnit) : ElabM (ForInStep PUnit) := do
    bindLocal a.name (← fresh (.valtype (← resolveValType a.id.loc a.ty.typ))) a.id.loc
    pure (.yield ())
  have next (a : Param) (s : State) : step a () m s = .ok (.yield (), addParam s a) := by
    have ty : resolveValType a.id.loc a.ty.typ m s = .ok (a.ty, s) := numeric _ _ _ a.width
    simp [step, ty, bind, ReaderT.bind, StateT.bind, Except.bind]
    rfl
  have go (ps : List Param) (s : State) :
      (forIn ps () step) m s = .ok ((), ps.foldl addParam s) := by
    induction ps generalizing s with
    | nil => rfl
    | cons a ps ih =>
      simp only [List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, next, ih,
        List.foldl_cons]
  simp only [enter, Signature.source, List.forIn_map]
  change ((forIn t.ps () step) >>= _) m {} = _
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, go]
  have ty : resolveValType loc .i32 m (t.ps.foldl addParam {}) = .ok (Elab.i32, start t.ps) :=
    numeric _ _ _ .i32
  cases hr : t.hasResult <;> simp [finish, hr, bind, ReaderT.bind, StateT.bind, Except.bind, ty] <;> rfl

private def bindings (ps : List Param) : List (String × LocalInfo) :=
  (ps.zipIdx.map fun (a, i) => (a.name, ⟨i, a.id.loc⟩)).reverse

-- Bindings are stacked in reverse order, while cell allocation follows source order.
private theorem start_spec (ps : List Param) :
    (start ps).store.nodes.size = ps.length ∧ (start ps).uninit = [] ∧
    (start ps).locals = bindings ps ∧
    ∀ (i : Nat) a, ps[i]? = some a → (start ps).store.get i = .valtype a.ty := by
  induction ps using List.reverseRecOn with
  | nil => simp [start, bindings]
  | append_singleton ps a ih =>
    have eq : start (ps ++ [a]) = addParam (start ps) a := by simp [start]
    obtain ⟨sz, hu, hl, hg⟩ := ih
    rw [eq]
    refine ⟨by simp [addParam, Store.make, sz], hu, ?_, ?_⟩
    · simp [addParam, sz, hl, bindings, List.zipIdx_append]
    · intro i b hb
      by_cases h : i < ps.length
      · rw [List.getElem?_append_left h] at hb
        exact Decompile.Param.get_make_old _ _ _ _ (hg i b hb)
      · have := (List.getElem?_eq_some_iff.mp hb).1
        have eqi : i = ps.length := by simp at this; omega
        subst i
        simp at hb
        subst b
        rw [← sz]
        exact Decompile.Param.get_make_new (start ps).store (.valtype a.ty)

private theorem absent {α : Type} (xs : List (String × α)) (key : String)
    (h : key ∉ xs.map Prod.fst) : xs.lookup key = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  simp only [bne_iff_ne]
  intro eq
  exact h (List.mem_map.mpr ⟨p, hp, eq.symm⟩)

private theorem lookup {α : Type} (xs : List (String × α)) (nm : String) (v : α)
    (nd : (xs.map Prod.fst).Nodup) (hv : (nm, v) ∈ xs) : xs.lookup nm = some v := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hv with eq | mem
    · subst a; simp
    · have ne : nm ≠ a.1 := fun e => fresh (List.mem_map.mpr ⟨_, mem, e⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne, ih rest mem]

private theorem binding_names (ps : List Param) :
    (bindings ps).map Prod.fst = (ps.map Param.name).reverse := by
  simp only [bindings, List.map_reverse, List.map_map]
  change ((ps.zipIdx.map (Param.name ∘ Prod.fst)).reverse) = _
  rw [← List.map_map, List.zipIdx_map_fst]

private theorem binding_lookup (ps : List Param) (nd : (ps.map Param.name).Nodup)
    (i : Nat) (a : Param) (hi : ps[i]? = some a) :
    (bindings ps).lookup a.name = some ⟨i, a.id.loc⟩ := by
  apply lookup _ _ _ (by simpa [binding_names] using nd)
  have h : (ps.zipIdx)[i]? = some (a, i) := by simp [hi]
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨(a, i), List.mem_of_getElem? h, rfl⟩)

-- Freshness rules out the suffix-allocating branch of Namespace.add.
private theorem lower_locals (t : Signature) (nd : (t.ps.map Param.name).Nodup)
    (free : ∀ a ∈ t.ps, a.name ∉ reservedWords) :
    (lowerEntry t).locals = (t.ps.map fun a => (a.name, a.name)).reverse := by
  let add (s : LState) (a : Param) :=
    let (w, ns) := s.ns.add a.name
    { s with ns, locals := (a.name, w) :: s.locals }
  have loop (ps : List Param) (s : LState) (h : (ps.map Param.name).Nodup)
      (fresh : ∀ a ∈ ps, a.name ∉ s.ns.existing.map Prod.fst) :
      (ps.foldl add s).locals = (ps.map fun a => (a.name, a.name)).reverse ++ s.locals := by
    induction ps generalizing s with
    | nil => simp
    | cons a ps ih =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
      have nm := absent _ _ (fresh a (by simp))
      let next := {s with ns := ⟨(a.name, 1) :: s.ns.existing⟩,
                          locals := (a.name, a.name) :: s.locals}
      have eq : add s a = next := by simp [add, Namespace.add, nm, next]
      have hn (b : Param) (hb : b ∈ ps) : b.name ∉ next.ns.existing.map Prod.fst := by
        have ne : b.name ≠ a.name := fun e => ha (List.mem_map.mpr ⟨b, hb, e⟩)
        simp [next, ne, fresh b (by simp [hb])]
      rw [List.foldl_cons, eq, ih next hs hn]
      simp [next]
  have clean : ∀ a ∈ t.ps, a.name ∉ ({} : LState).ns.existing.map Prod.fst := by
    simpa [Namespace.make, Function.comp_def] using free
  simp only [lowerEntry, Signature.source, List.foldl_map]
  change (t.ps.foldl add {}).locals = _
  simp [loop t.ps {} nd clean]

private theorem entry (ts : List Signature) (fs : List Decl) (t : Signature) (r : String → String)
    (nd : (t.ps.map Param.name).Nodup) (free : ∀ a ∈ t.ps, a.name ∉ reservedWords) :
    Entry t (finish t) (localScope ts fs t r) := by
  obtain ⟨sz, hu, hl, hg⟩ := start_spec t.ps
  have keys : (finish t).locals = bindings t.ps := by
    unfold finish; split <;> exact hl
  constructor
  · cases h : t.hasResult <;> simp [finish, Signature.ret, h, Store.make, sz]
  · unfold finish; split <;> exact hu
  · cases h : t.hasResult <;> simp [finish, Signature.ret, h, sz]
  · cases h : t.hasResult
    · simp [Signature.ret, h]
    · simp only [finish, Signature.ret, h, ↓reduceIte, Option.mem_some_iff]
      intro c hc
      subst c
      rw [← sz]
      exact Decompile.Param.get_make_new (start t.ps).store (.valtype Elab.i32)
  · rw [keys, binding_names]
  · intro i a hi
    refine ⟨by rw [keys, binding_lookup _ nd i a hi], ?_, ?_, ?_⟩
    · unfold finish; split
      · exact Decompile.Param.get_make_old _ _ _ _ (hg i a hi)
      · exact hg i a hi
    · rw [lower_locals t nd free]
      apply lookup _ _ _ (by simpa [Function.comp_def] using nd)
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨a, List.mem_of_getElem? hi, rfl⟩)
    · have atIdx := slot _ nd i a.name "local" (by simp [hi])
      simpa [localScope, funcType, Signature.source, Param.name, Function.comp_def] using atIdx

private theorem continuation (cfg : Config) (m : ModuleEnv) (d : Decl) (s : State)
    (setup : enter d.sig d.id.loc m {} = .ok ((), s)) :
    Elab.run m (elabFuncWith cfg (d.sig.source.params.map (·.desc)) d.sig.source.results
      d.body d.id.loc) =
      (elabFuncWithBody cfg d.sig.source.results d.body d.id.loc none s.returns m s).map
        (fun (is, st) => (is, st.store)) := by
  have eq : elabFuncWith cfg (d.sig.source.params.map (·.desc)) d.sig.source.results
      d.body d.id.loc = withScope (do
        enter d.sig d.id.loc
        elabFuncWithBody cfg d.sig.source.results d.body d.id.loc none (← get).returns) := by
    simp only [elabFuncWith, enter, bind_assoc]
    generalize elabFuncWithBody cfg d.sig.source.results d.body d.id.loc none = k
    rfl
  rw [eq]
  generalize elabFuncWithBody cfg d.sig.source.results d.body d.id.loc none = k
  simp only [Elab.run, withScope, bind, ReaderT.bind, StateT.bind, Except.bind,
    get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLiftT.monadLift,
    MonadLift.monadLift, pure, ReaderT.pure, StateT.pure, Except.pure, setup,
    ReaderT.run, StateT.run]
  cases k s.returns m s <;> rfl

private theorem lowerPrefix (lanes : List LowerLane) (t : Typing) (d : Decl)
    (is : List TypedInstr) :
    lowerFuncWith lanes t d.id (some d.sig.id) (some d.sig.source) is [] =
      ((is.mapM (lowerWith lanes)) t (lowerEntry d.sig)).map (fun (code, st) =>
        .func (some d.name) (d.useType t.info.remap) st.allocated.reverse code.flatten [] none) := by
  unfold lowerFuncWith
  generalize is.mapM (lowerWith lanes) = k
  change (k t (lowerEntry d.sig) >>= _) = _
  cases k t (lowerEntry d.sig) <;> rfl

private theorem signatures (p : Site) (f g : Decl) (h : Call p f g) :
    sigOf g.sig.source = p.sig f.sig.ret ∧
    g.sig.ps.map Param.bin = p.reads.map Read.binaryType := by
  let src : Silmaril.Wasm.IntType → ValType := fun w =>
    (match w with | .i32 => Elab.i32 | .i64 => Elab.i64).typ
  let bin : Silmaril.Wasm.IntType → Target.BValType := fun w =>
    match w with | .i32 => .i32 | .i64 => .i64
  have hs := congrArg (List.map src) h.inputs.symm
  have hb := congrArg (List.map bin) h.inputs.symm
  simp only [List.map_map] at hs hb
  refine ⟨?_, hb⟩
  simp only [sigOf, Site.sig, Signature.source, List.map_map, Signature.ret, h.result]
  cases g.sig.hasResult <;> exact congrArg (fun vs => FuncSig.mk vs _) hs

private theorem prepare (ts : List Signature) (fs : List Decl) (R : Reuse)
    (p : Site) (f g : Decl) (j : Silmaril.Wasm.FuncIdx)
    (ord : Ordered ts fs) (hj : fs[j.toNat]? = some g) (h : Call p f g)
    (tys : List (String × SubType)) (m : ModuleEnv) (s : State)
    (hm : m.functions = fs.map (fun d => (d.name, sigOf d.sig.source)))
    (ent : Entry f.sig s (localScope ts fs f.sig R.remap)) :
    p.prepared f.sig.ret m s ∧
      p.names { typeInfo tys with remap := R.remap } (lowerEntry f.sig)
        (localScope ts fs f.sig R.remap) j ∧
      (∀ r ∈ p.reads, (f.sig.ps.map Param.bin)[r.idx.toNat]? = some r.binaryType) := by
  have noLocal : s.locals.lookup p.func.desc = none :=
    absent _ _ (by simpa [ent.keys, h.target] using h.direct)
  have fn : m.functions.lookup p.func.desc = some (p.sig f.sig.ret) := by
    rw [h.target, hm, ← (signatures p f g h).1]
    apply lookup _ _ _ (by simpa [Function.comp_def] using ord.funcs)
    exact List.mem_map.mpr ⟨g, List.mem_of_getElem? hj, rfl⟩
  have tgt : (localScope ts fs f.sig R.remap).funcs.resolve "function" (index R.remap p.func) =
      .ok j.toNat := by
    have abs := slot _ ord.funcs j.toNat g.name "function" (by simp [hj])
    simpa [index, Reuse.remap, h.target, h.plain, localScope, scope, spaces] using abs
  have each (r : Read) (hr : r ∈ p.reads) :
      r.bound s ∧ (lowerEntry f.sig).locals.lookup r.name.desc = some r.emitted ∧
      (localScope ts fs f.sig R.remap).locals.resolve "local" (.id r.emitted) = .ok r.idx.toNat ∧
      (f.sig.ps.map Param.bin)[r.idx.toNat]? = some r.binaryType := by
    obtain ⟨a, ha, name, emitted, w⟩ := h.reads r hr
    obtain ⟨bind, ty, lower, loc⟩ := ent.params _ a ha
    simp only [Read.bound, name, emitted, List.getElem?_map, ha, Option.map_some]
    refine ⟨⟨_, bind, by simp [ent.initialized], ?_⟩, lower, loc, ?_⟩
    · cases hty : a.width <;> simpa [Read.ty, Param.ty, w, hty] using ty
    · cases hty : a.width <;> simp [Read.binaryType, Param.bin, w, hty]
  exact ⟨⟨noLocal, fn, fun r hr => (each r hr).1, ent.returns, ent.settled⟩,
    ⟨fun r hr => (each r hr).2.1, fun r hr => (each r hr).2.2.1, tgt⟩,
    fun r hr => (each r hr).2.2.2⟩

open Binary.MultiFnFrame.LocalReads

theorem checked (ts : List Signature) (fs : List Decl) (ord : Ordered ts fs)
    (k : Nat) (j : Silmaril.Wasm.FuncIdx) (f g : Decl)
    (caller : fs[k]? = some f) (callee : fs[j.toNat]? = some g)
    (p : Site) (call : Call p f g) (R : Reuse) (L : Lower.GC.LEnv)
    (body : Decl → List Target.TInstr) (us : Resolve.TypeUses)
    (F : Silmaril.Wasm.Binary.Core.Forms) :
    let src := fields ts fs
    let fr := funcRefsOf src false
    let e := localScope ts fs f.sig R.remap
    let out := sections ts fs
    let xs := p.reads.map Read.idx
    Declarations ts fs R body us ∧
    out.functions[k]? = some f.slot ∧ out.funcTypes[j.toNat]? = some g.slot ∧
    ∃ tys m s,
      let info := { typeInfo tys with remap := R.remap }
      Setup ts fs f R tys m s ∧
      p.prepared f.sig.ret m s ∧ p.names info (lowerEntry f.sig) e j ∧
      p.Compiles f.sig.ret fr m s L info (lowerEntry f.sig) e us j ∧
      Validate.checkCode out (Validate.moduleCtx out false) ⟨[], tailBody xs j⟩ k = .ok () ∧
      Binary.Decode.Emits (Binary.expr (tailBody xs j)) (tailBytes xs j) ∧
      Silmaril.Wasm.Binary.Core.Expr F (tailBytes xs j) (tailCore xs j) ∧
      Binary.Decode.exprOf ⟨(tailBytes xs j).toArray⟩ = .ok (tailBody xs j) ∧
      (tailBytes xs j).length ≤ 6 * p.reads.length + 7 := by
  let out := sections ts fs
  have a : out.functions[k]? = some f.slot := by simp [out, sections, caller]
  have b : out.funcTypes[j.toNat]? = some g.slot := by
    simp [out, sections, Target.Module.funcTypes, Target.Module.funcImportTypes,
      Target.Module.flatImports, callee]
  have ft := sigAt ts fs false _ _ (ord.slots f (List.mem_of_getElem? caller)).1
  have gt := sigAt ts fs false _ _ (ord.slots g (List.mem_of_getElem? callee)).1
  have ret : (g.sig.ret.toList.map fun _ => Target.ValType.i32 : List Target.BValType) =
      f.sig.ret.toList.map (fun _ => .i32) := by
    simp only [Signature.ret, call.result]
    cases g.sig.hasResult <;> rfl
  rw [(signatures p f g call).2, ret] at gt
  have num : (f.sig.ps.map Param.bin).all Validate.isNumVec := by
    simp only [List.all_eq_true, List.forall_mem_map]
    intro x hx
    unfold Param.bin; cases x.width <;> rfl
  obtain ⟨tys, m, hc, hm⟩ := collect ts fs
  have setup := enter_run m f.id.loc f.sig
  have ent := entry ts fs f.sig R.remap call.params call.fresh
  obtain ⟨prep, names, args⟩ := prepare ts fs R p f g j ord callee call tys m _ hm ent
  refine ⟨⟨fun t _ => typeField _ t, spaces_run .., explicit_run ..,
    decls_run _ _ _ _ _ ord.types ord.slots⟩, a, b, tys, m, finish f.sig,
    ⟨hc, hm, setup, ent, fun cfg => continuation cfg m f _ setup,
      fun lanes t is => lowerPrefix lanes t f is⟩, prep, names, ?_⟩
  exact Lower.BecomeReads.checked _ _ _ _ _ _ _ _ _ _ _ prep names out false
    k f.slot g.slot _ a b ft gt num args F

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.BecomeEnv
