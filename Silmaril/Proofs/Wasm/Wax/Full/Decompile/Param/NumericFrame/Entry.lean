module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Elab
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Grammar
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DDeclLower.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.DLocalElab.Thms

@[expose] public section

/-! Bind parameters and declared locals in source order in both compiler stages. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param ElabSteps

private theorem different {i j : Nat} (h : i ≠ j) : Convert.localName i ≠ Convert.localName j :=
  fun e => h (localName_injective e)

structure Names (k : Nat) (s : Lower.LState) : Prop where
  fresh : ∀ i, k ≤ i → s.ns.existing.lookup (Convert.localName i) = none
  used : ∀ i, i < k → s.locals.lookup (Convert.localName i) = some (Convert.localName i)

private theorem start : Names 0 {} := by
  refine ⟨fun i _ => ?_, by simp⟩
  change (Lower.reservedWords.map (·, 1)).lookup (Convert.localName i) = none
  simp [List.lookup_eq_none_iff]
  rintro _ hx rfl; exact localName_not_reserved i hx

private theorem Names.next {k s} (h : Names k s) (alloc) :
    Names (k + 1) { s with ns := ⟨(Convert.localName k, 1) :: s.ns.existing⟩,
                           locals := (Convert.localName k, Convert.localName k) :: s.locals,
                           allocated := alloc } := by
  constructor
  · intro i hi
    simp [List.lookup_cons, beq_false_of_ne (different (show i ≠ k by omega)), h.fresh i (by omega)]
  · intro i hi
    by_cases e : i = k
    · subst i; simp
    · simp [List.lookup_cons, beq_false_of_ne (different e), h.used i (by omega)]

private theorem params_lower {k ts ps} (h : At true k ts ps) {s} (hs : Names k s) :
    let q := ps.foldl Fragment.lowerParam s
    Names (k + ts.length) q ∧ q.allocated = s.allocated := by
  induction h generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | @cons k t ts ps x l ht ih =>
    have hq := ih (hs.next s.allocated)
    simp only [List.foldl_cons, Fragment.lowerParam, paramAt, ↓reduceIte, Lower.Namespace.add,
      hs.fresh _ (le_refl _), List.length_cons, show k + (ts.length + 1) = k + 1 + ts.length by omega]
    exact hq

theorem At.entry {ts ps} (h : At true 0 ts ps) :
    Names ts.length (Fragment.lowerEntry none ps) ∧ (Fragment.lowerEntry none ps).allocated = [] := by
  simpa [Fragment.lowerEntry] using params_lower h start

theorem Decls.lower {k ts ds} (h : Decls k ts ds) (T : Typing) (L : Lower.GC.LEnv)
    (s : Lower.LState) (hs : Names k s) :
    ∃ cs q, (((ds.map typedDeclAt).mapM (Lower.lowerWith (Lower.lanesWith L))).run T).run s =
      .ok (cs, q) ∧ cs.flatten = [] ∧ Names (k + ts.length) q ∧
      q.allocated.reverse = s.allocated.reverse ++ bindings ts k := by
  induction h generalizing s with
  | nil => exact ⟨[], s, rfl, rfl, hs, by simp [bindings]⟩
  | @cons k t i ts is hd ht ih =>
    let w := Convert.localName k
    let s' := declStep s w (tval t)
    obtain ⟨cs, q, eq, hc, hn, hq⟩ := ih s' (hs.next _)
    have run : ((Lower.lowerWith (Lower.lanesWith L) (typedDeclAt i)).run T).run s = .ok ([], s') := by
      obtain ⟨x, l, g, rfl, hx, hg⟩ := hd
      rw [← Lower.Total.lowerAt_lanesWith L 1]
      exact lowerAt_typedDecl _ T s 0 t k x l g hx hg (hs.fresh _ (le_refl k))
    refine ⟨[] :: cs, q, ?_, hc, by simpa [Nat.add_assoc, Nat.add_comm 1] using hn, ?_⟩
    · simp only [ReaderT.run, StateT.run] at eq run
      simp only [List.map_cons, List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind,
        StateT.bind, Except.bind, run, eq]; rfl
    · simp [hq, s', declStep, bindings, w]

def push (s : State) (k : Nat) (t : Wasm.IntType) (l : Loc) : State :=
  { s with store := (s.store.make (.valtype (kVal t))).2,
           locals := (Convert.localName k, ⟨s.store.nodes.size, l⟩) :: s.locals }

theorem Slots.push {ts s} (h : Slots ts s) (t l) :
    Slots (ts ++ [t]) (push s ts.length t l) := by
  have r := region_make h.desc (kVal t)
  refine ⟨r.desc, h.init, ?_, fun k u hu => ?_⟩
  · intro j
    simp [NumericFrame.push, List.lookup_cons, beq_false_of_ne (funcName_ne_localName j ts.length), h.noFn]
  · by_cases hk : k < ts.length
    · rw [List.getElem?_append_left hk] at hu
      obtain ⟨v, hv, ht⟩ := (h.transfer r.desc r.ext).lookup _ _ hu
      refine ⟨v, ?_, ht⟩
      simpa [NumericFrame.push, List.lookup_cons, beq_false_of_ne (different (Nat.ne_of_lt hk))] using hv
    · have lt := (List.getElem?_eq_some_iff.mp hu).1
      simp only [List.length_append, List.length_singleton] at lt
      have : k = ts.length := by omega
      subst k
      simp at hu
      subst u
      exact ⟨⟨s.store.nodes.size, l⟩, by simp [NumericFrame.push], fresh_get _ _⟩

def bindParams (ps : List ParamAt) : ElabM Unit :=
  forIn (ps.map (·.desc)) () fun (n, t) _ => do
    if let some n := n then bindLocal n.desc (← fresh (.valtype (← resolveValType n.loc t))) n.loc
    pure (.yield ())

private theorem params_run {k ts ps} (h : At true k ts ps) (env : ModuleEnv)
    (us : List Wasm.IntType) (s : State) (hk : us.length = k) (hs : Slots us s) :
    ∃ q, ((bindParams ps).run env).run s = .ok ((), q) ∧ Slots (us ++ ts) q := by
  induction h generalizing us s with
  | nil => exact ⟨s, rfl, by simpa using hs⟩
  | @cons k t ts ps x l ht ih =>
    subst k
    obtain ⟨q, eq, hq⟩ := ih (us ++ [t]) _ (by simp) (hs.push t x)
    refine ⟨q, ?_, by simpa using hq⟩
    have hv := resolveValType_int x t env s
    simp only [ReaderT.run, StateT.run] at hv
    simp only [bindParams, List.map_cons, List.forIn_cons, paramAt, ↓reduceIte, vt,
      ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, hv]
    exact eq

theorem At.init {ts ps} (h : At true 0 ts ps) (env : ModuleEnv) :
    ∃ s, ((bindParams ps).run env).run {} = .ok ((), s) ∧ Slots ts s := by
  exact params_run h env [] {} rfl ⟨by simp [StoreDesc], rfl, fun _ => rfl, by simp⟩

def reset (s : State) : State := { s with reachable := true, holes := [], blockArgs := #[] }

theorem Slots.reset {ts s} (h : Slots ts s) : Slots ts (reset s) :=
  ⟨h.desc, h.init, h.noFn, h.lookup⟩

theorem Decls.run {k ts ds} (h : Decls k ts ds) (env : ModuleEnv) (cfg : Config)
    (us : List Wasm.IntType) (s : State) (hk : us.length = k) (hs : Slots us s) :
    ∃ q, Run (elabWith cfg) env ds s (ds.map typedDeclAt) q ∧
      Slots (us ++ ts) q ∧ Ext s.store q.store ∧ q.labels = s.labels := by
  induction h generalizing us s with
  | nil => exact ⟨s, ⟨rfl, rfl⟩, by simpa using hs, ⟨le_refl _, fun _ _ => rfl⟩, rfl⟩
  | @cons k t i ts is hd ht ih =>
    subst k
    obtain ⟨x, _, he⟩ := elabAt_declShaped cfg env t hd (dispatchFuel - 1) (reset s)
    let p := push (reset s) us.length t x.loc
    obtain ⟨q, eq, hq, ex, hl⟩ := ih (us ++ [t]) p (by simp) (hs.reset.push t x.loc)
    refine ⟨q, ⟨_, p, _, rfl, ?_, eq⟩, by simpa using hq, trans (made _ _) ex, hl⟩
    obtain ⟨y, l, g, rfl, _, _⟩ := hd
    refine ⟨?_, fun _ => rfl, rfl, rfl, rfl, he, rfl, rfl⟩
    rw [holeEvents_eq]
    simp [Instr.desc, Instr.info, holeEvents.prefix, holeEvents.children]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
