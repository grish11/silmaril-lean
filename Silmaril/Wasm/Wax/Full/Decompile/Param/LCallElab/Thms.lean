module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLitElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DSeqElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallElab

@[expose] public section

/-! # Production elaboration of located `LCTree` bodies

**Expressions** (`LCTree.elabAt_shaped`). Production `elabAt` at any fuel `n + 1` with
`n ≥ e.elabDepth` turns a located expression shaped as `e : LCTree t m` into `e.typedAt i c`,
with cells numbered from the store's size `c`. The premises:
* every local `x_k`, `k < m`, is bound to an initialized cell of the function's width
  (`LocalsTypedN`);
* every call target `j` has the tree's width (`e.callsOk ws`), and the environment gives it the
  signature `(t, t) → t` (`hsig`);
* no function name is bound as a local, so a callee resolves to the function.
The new region satisfies the flexible invariant `StoreInvS` (`KTreesLitElab`): every cell holds
the width's type, except that the root may still be a flexible integer literal type.

**Writes** (`LCTree.elabAt_setLocal`). `x_k = v`, with `x_k` bound to a cell of the width, checks
`v` against that type. The check settles the root, so the region satisfies `StoreInv` and the
local is initialized.

**The function** (`elabFuncWith_lc_total`). Production `elabFuncWith`, as `LCFnBody` runs it, on the
statements `let x_2; …; let x_{nl+1}`, then the writes, then the value. It returns the declared
locals' typed declarations, the typed writes and the typed value, with cells numbered from `3`,
and a store satisfying `StoreInv … 3`. Neither the writes nor the value require
a depth bound. The induction along `nestDepth` covers the structural fallback and the
ordinary dispatcher steps. The earlier bounded statements remain available. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The dispatcher on a shaped `LCTree`.** The only flexible root left is the tree's own. -/
theorem LCTree.elabAt_shaped {t : Silmaril.Wasm.IntType} {m : Nat}
    (fr : List (String × String × Bool)) (env : ModuleEnv) (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {e : LCTree t m} {i : Instr Loc} (hsh : e.Shaped i) (hc : e.callsOk ws = true) :
    ∀ n, e.elabDepth ≤ n → ∀ s, LocalsTypedN s (kVal t) m → StoreDesc s.store →
      (∀ j, s.locals.lookup (Convert.funcName j) = none) →
      ∃ st', ((elabAt (configWith fr false) (n + 1) i).run env).run s =
          .ok (e.typedAt i s.store.nodes.size, { s with store := st' }) ∧
        st'.nodes.size = s.store.nodes.size + e.cellCount ∧
        StoreInvS st' s.store.nodes.size (kVal t) [st'.find (e.cell s.store.nodes.size)] ∧
        ∀ j, j < s.store.nodes.size → st'.nodes[j]? = s.store.nodes[j]? :=
  fun n _ =>
    Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabAt_shaped fr env ws hsig hsh hc (n + 1)

/-- **A write `x_k = v`** to a bound local of the width: the value is checked against the
local's type, settling its root. -/
theorem LCTree.elabAt_setLocal {t : Silmaril.Wasm.IntType} {m : Nat}
    (fr : List (String × String × Bool)) (env : ModuleEnv) (ws : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws[j]? = some t → env.functions.lookup (Convert.funcName j) = some (kSig t))
    {k : Nat} {e : LCTree t m} {j : Instr Loc} (hsh : e.SetLocal k j)
    (hc : e.callsOk ws = true) (n : Nat) (hd : e.elabDepth ≤ n) (s : State)
    (hs : LocalsTypedN s (kVal t) m) (hds : StoreDesc s.store)
    (hnl : ∀ j, s.locals.lookup (Convert.funcName j) = none)
    (l : LocalInfo) (hl : s.locals.lookup (Convert.localName k) = some l)
    (hlt : s.store.get l.cell = .valtype (kVal t)) :
    ∃ st', ((elabAt (configWith fr false) (n + 3) j).run env).run s =
        .ok (e.typedSetAt j s.store.nodes.size,
          { s with store := st', uninit := s.uninit.erase l.cell }) ∧
      st'.nodes.size = s.store.nodes.size + e.cellCount ∧
      StoreInv st' s.store.nodes.size (kVal t) ∧
      ∀ i, i < s.store.nodes.size → st'.nodes[i]? = s.store.nodes[i]? := by
  have _ := hd
  exact Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabAt_setLocal fr env ws hsig hsh hc
    (n + 2) s hs hds hnl l hl hlt

/-- **The function entry** of a declared-local body with `LCTree` writes and value. -/
theorem elabFuncWith_lc_total {t : Silmaril.Wasm.IntType} (fr : List (String × String × Bool))
    (fenv : ModuleEnv) (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + lcCells ws)], st) ∧
      st.nodes.size = 3 + nl + lcCells ws + e.cellCount ∧ StoreInv st 3 (kVal t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.elabFuncWith_lc_total fr fenv ws0 hsig nl ws e ds js
    i hds hjs hw hsh hc loc x0 x1 hx0 hx1

/-- Compatibility with the earlier depth-bounded function statement. -/
theorem elabFuncWith_lc {t : Silmaril.Wasm.IntType} (fr : List (String × String × Bool))
    (fenv : ModuleEnv) (ws0 : List Silmaril.Wasm.IntType)
    (hsig : ∀ j, ws0[j]? = some t → fenv.functions.lookup (Convert.funcName j) = some (kSig t))
    (nl : Nat) (ws : List (Fin (2 + nl) × LCTree t (2 + nl)))
    (e : LCTree t (2 + nl)) (ds js : List (Instr Loc)) (i : Instr Loc)
    (hds : List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds)
    (hjs : List.Forall₂ (fun w j => w.2.SetLocal w.1.val j) ws js)
    (hw : ∀ w ∈ ws, w.2.callsOk ws0 = true ∧ w.2.elabDepth ≤ 99997) (hsh : e.Shaped i)
    (hc : e.callsOk ws0 = true) (hd : e.elabDepth ≤ 99999) (loc : Loc)
    (x0 x1 : Ident) (hx0 : x0.desc = Convert.localName 0) (hx1 : x1.desc = Convert.localName 1) :
    ∃ st, Elab.run fenv (elabFuncWith (configWith fr false)
        [(some x0, Convert.numType (.int t)), (some x1, Convert.numType (.int t))]
        [Convert.numType (.int t)] (ds ++ js ++ [i]) loc none) =
        .ok (ds.map typedDeclAt ++ lcTypedSets ws js (3 + nl) ++
          [e.typedAt i (3 + nl + lcCells ws)], st) ∧
      st.nodes.size = 3 + nl + lcCells ws + e.cellCount ∧ StoreInv st 3 (kVal t) := by
  have _ := hd
  exact elabFuncWith_lc_total fr fenv ws0 hsig nl ws e ds js i hds hjs
    (fun w h => (hw w h).1) hsh hc loc x0 x1 hx0 hx1

/-- The value cell of a tree lies among the tree's own cells. -/
theorem LCTree.cell_range {t : Silmaril.Wasm.IntType} {n0 : Nat} (c : LCTree t n0) (k : Nat) :
    k ≤ c.cell k ∧ c.cell k < k + c.cellCount :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.cell_range c k

/-- The typed tree of a shaped instruction is annotated with exactly its value cell. -/
theorem LCTree.typedAt_cells {t : Silmaril.Wasm.IntType} {n0 : Nat} {c : LCTree t n0}
    {i : Instr Loc} (h : c.Shaped i) (k : Nat) : (c.typedAt i k).info.cells = #[c.cell k] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.typedAt_cells h k

namespace ElabSteps

variable {t : Silmaril.Wasm.IntType} {n0 : Nat}

theorem go_desc (st : Store) (hd : StoreDesc st) :
    ∀ c, c < st.nodes.size → ∀ n, c < n →
      (∃ w, st.nodes[Store.find.go st n c]? = some (.root w)) ∧ Store.find.go st n c ≤ c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.go_desc st hd

theorem find_boundsS (st : Store) (base : Nat) (T : IValType) (rs : List Cell)
    (hi : StoreInvS st base T rs) (c : Nat) (hb : base ≤ c) (hc : c < st.nodes.size) :
    base ≤ st.find c ∧ st.find c ≤ c ∧
      st.nodes[st.find c]? = some (Node.root (st.get c)) ∧
      (st.get c = .valtype T ∨ (st.find c ∈ rs ∧ FlexInt (st.get c))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.find_boundsS st base T rs hi c hb hc

theorem find_root (st : Store) (r : Nat) (w : InferredType)
    (h : st.nodes[r]? = some (Node.root w)) : st.find r = r :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.find_root st r w h

theorem find_link (st : Store) (hd : StoreDesc st) (c d : Nat)
    (h : st.nodes[c]? = some (Node.link d)) : st.find c = st.find d :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.find_link st hd c d h

theorem merge_nodes (st : Store) (a b : Cell) (v : InferredType) (hd : StoreDesc st)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size) (hne : st.find a ≠ st.find b) :
    (st.merge a b v).nodes =
      (st.nodes.setIfInBounds (st.find b) (.link (st.find a))).setIfInBounds (st.find a)
        (.root v) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.merge_nodes st a b v hd ha hb hne

theorem find_eq_of_agree (st st' : Store) (hd : StoreDesc st) (c : Nat) (hc : c < st.nodes.size)
    (hc' : c < st'.nodes.size) (hag : ∀ i, i ≤ c → st.nodes[i]? = st'.nodes[i]?) :
    st.find c = st'.find c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.find_eq_of_agree st st' hd c hc hc' hag

theorem seqWith_run (recur : Instr Loc → ElabM TypedInstr)
    (tr : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr))) (env : ModuleEnv)
    (body : List (Instr Loc)) (s : State) (outs : List TypedInstr) (σ' : State)
    (hrun : Run recur env body { s with reachable := true } outs σ') :
    ((seqWith recur body tr).run env).run s =
      .ok ((outs, outs.foldl (fun st j' => st ++ j'.info.cells) #[], true),
        { σ' with holes := s.holes, blockArgs := #[], locals := s.locals,
                  seqUninit := σ'.uninit,
                  uninit := s.uninit ++ σ'.uninit.filter (· ∉ s.uninit) }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.seqWith_run recur tr env body s outs σ' hrun

theorem checkWith_num (h : Hooks) (loc : Loc) (v : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hv : s.store.get v = .valtype ⟨vt, al⟩) :
    ((checkWith h loc v ⟨vt, none⟩).run env).run s = .ok ((), s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.checkWith_num h loc v env s vt al hnum hv

theorem checkValues_num (h : Hooks) (loc : Loc) (v r : Cell) (env : ModuleEnv) (s : State)
    (vt : ValType) (al al' : Option String) (hnum : vt = .i32 ∨ vt = .i64)
    (hr : s.store.get r = .valtype ⟨vt, al⟩) (hv : s.store.get v = .valtype ⟨vt, al'⟩) :
    ((checkValues h loc #[v] #[r]).run env).run s = .ok ((), s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.checkValues_num h loc v r env s vt al al' hnum hr hv

theorem resolveValType_int (loc : Loc) (t : Silmaril.Wasm.IntType) (env : ModuleEnv) (s : State) :
    ((resolveValType loc (Convert.numType (.int t))).run env).run s =
      .ok (⟨Convert.numType (.int t), none⟩, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.resolveValType_int loc t env s

theorem litTyped_cells (t : Silmaril.Wasm.IntType) (b : BitVec t.width) (lo lop li lc : Loc)
    (k : Nat) : (litTypedOf (kLitAt t b lo lop li lc) k).info.cells = #[k + litCells t - 1] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.litTyped_cells t b lo lop li lc k

theorem core_step (cfg : Config) (env : ModuleEnv) (i : Instr Loc)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (hi : ∀ z l, nestDepth (.mk (.int z) l {}) < nestDepth i →
      CoreRun env (.mk (.int z) l {}) (ei (.mk (.int z) l {}))) :
    CoreRun env i (elabDescWith cfg ei ec i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.core_step cfg env i ei ec hi

theorem lit_step_eq (fr : List (String × String × Bool)) (env : ModuleEnv)
    (ei : Instr Loc → ElabM TypedInstr) (ec : IValType → Instr Loc → ElabM TypedInstr)
    (b : BitVec t.width) (lo lop li lc : Loc) (s : State)
    (hi : ∀ j, nestDepth j < nestDepth (kLitAt t b lo lop li lc) → CoreRun env j (ei j)) :
    ((elabDescWith (configWith fr false) ei ec (kLitAt t b lo lop li lc)).run env).run s =
      ((elabAt (configWith fr false) 3 (kLitAt t b lo lop li lc)).run env).run s :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.lit_step_eq fr env ei ec b lo lop li lc s hi

theorem holeEvents_shaped {c : LCTree t n0} {i : Instr Loc} (hsh : c.Shaped i) :
    (holeEvents i).filter (·.1) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.holeEvents_shaped hsh

theorem shaped_kcallArg {c : LCTree t n0} {i : Instr Loc} (h : c.Shaped i) :
    KCallArg i.desc :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElab.shaped_kcallArg h

theorem run_append {recur : Instr Loc → ElabM TypedInstr} {env : ModuleEnv} :
    ∀ (a b : List (Instr Loc)) (σ : State) (oa : List TypedInstr) (σ1 : State)
      (ob : List TypedInstr) (σ2 : State),
      Run recur env a σ oa σ1 → Run recur env b σ1 ob σ2 →
      Run recur env (a ++ b) σ (oa ++ ob) σ2 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.run_append

theorem mapM_append_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr))
    (xs ys : List TypedInstr) (T : Typing) (st st1 st2 : Lower.LState)
    (rs1 rs2 : List (List Target.TInstr))
    (h1 : ((xs.mapM f).run T).run st = .ok (rs1, st1))
    (h2 : ((ys.mapM f).run T).run st1 = .ok (rs2, st2)) :
    (((xs ++ ys).mapM f).run T).run st = .ok (rs1 ++ rs2, st2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.mapM_append_ok f xs ys T st st1 st2 rs1 rs2 h1 h2

theorem foldl_decls (ds : List (Instr Loc)) (st : Array Cell) :
    (ds.map typedDeclAt).foldl (fun st j' => st ++ j'.info.cells) st = st :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallElabKit.foldl_decls ds st

end ElabSteps

end Silmaril.Wasm.Wax.Full.Decompile.Param
