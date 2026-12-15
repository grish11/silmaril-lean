module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyFolds

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

def Row.group (r : Row) := groupB r.F r.F.result
def Row.known (r : Row) := (r.i, sigB r.F r.F.result)
def Row.use (r : Row) := useT r.F r.i

def tSpace (n : Nat) : Resolve.Space := ((List.range n).map fun i => some (Convert.typeName i)).toArray

def spacesEnv (n : Nat) : Resolve.Env := { types := tSpace n, funcs := fnSpace n }

def resolver (rs : List Row) := { spacesEnv rs.length with funcTypes := rs.map Row.known }

private def addT (b : Resolve.Env) (r : Row) :=
  { b with types := b.types.push (some (Convert.typeName r.i)) }

private def addF (b : Resolve.Env) (r : Row) :=
  { b with funcs := b.funcs.push (some (Convert.funcName r.i)) }

theorem spaces (rs code) (ord : Ordered rs) :
    Resolve.spaces (text rs code).fields = .ok (spacesEnv rs.length) := by
  have a (xs : List Row) (b) : xs.foldl addT b =
      { b with types := b.types ++ (xs.map fun r => some (Convert.typeName r.i)).toArray } := by
    induction xs generalizing b <;> simp_all [addT, Array.push]
  have g (xs : List Row) (b) : xs.foldl addF b =
      { b with funcs := b.funcs ++ (xs.map fun r => some (Convert.funcName r.i)).toArray } := by
    induction xs generalizing b <;> simp_all [addF, Array.push]
  unfold Resolve.spaces text
  dsimp only
  rw [loops rs _ _ addT addF _ _ ?ty (fun _ _ _ => rfl)]
  · simp [a, g, spacesEnv, tSpace, fnSpace, ← (show rs.map Row.i = List.range rs.length from ord),
      Function.comp_def]; rfl
  · intro r _ b
    simp [Row.typeOut, typeT, Resolve.fieldImports, addT, Array.push]

private abbrev Acc :=
  List Target.BRecType × List (Nat × Target.BFuncType) × List (Nat × Target.BFuncType) × Nat

private def add (b : Acc) (r : Row) : Acc :=
  let v := (b.2.2.2, sigB r.F r.F.result)
  (b.1 ++ [r.group], b.2.1 ++ [v], b.2.2.1 ++ [v], b.2.2.2 + 1)

private theorem groups (rs : List Row) (b : Acc) (h : rs.map Row.i = List.range' b.2.2.2 rs.length) :
    rs.foldl add b = (b.1 ++ rs.map Row.group, b.2.1 ++ rs.map Row.known,
      b.2.2.1 ++ rs.map Row.known, b.2.2.2 + rs.length) := by
  induction rs generalizing b with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    rw [List.foldl_cons, ih _ h.2]
    simp [add, Row.known, h.1, Nat.add_assoc, Nat.add_comm 1]

theorem explicit (rs code) (ord : Ordered rs) :
    Resolve.explicitTypes (spacesEnv rs.length) (text rs code).fields =
      .ok (rs.map Row.group, rs.map Row.known, rs.map Row.known) := by
  unfold Resolve.explicitTypes text
  dsimp only
  rw [loops rs _ _ add (fun b _ => b) _ _ ?ty (fun _ _ _ => rfl)]
  · rw [keep, groups rs _ (by simpa [Ordered, List.range_eq_range'] using ord)]
    rfl
  · intro r _ b
    simp only [Row.typeOut, typeT, mapM_one, Resolve.explicitTypes.subType, resolve_sig]
    rfl

private theorem tSpace_hits (j : Nat) : ∀ n : Nat,
    (((tSpace n).toList.zipIdx.filter (·.1 == some (Convert.typeName j))).map (·.2)) =
      if j < n then [j] else []
  | 0 => by simp [tSpace]
  | n + 1 => by
    have ih := tSpace_hits j n
    simp only [tSpace, List.toList_toArray] at ih ⊢
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.filter_append, List.map_append,
      ih]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, List.zipIdx_cons,
      List.zipIdx_nil, zero_add, List.filter_cons, List.filter_nil]
    by_cases hj : j < n
    · have hne : Convert.typeName n ≠ Convert.typeName j := fun h => by
        have := typeName_inj h; omega
      simp [hj, hne, show j < n + 1 by omega]
    · by_cases hjn : j = n
      · subst hjn; simp
      · have hne : Convert.typeName n ≠ Convert.typeName j := fun h => hjn (typeName_inj h).symm
        simp [hj, hne, show ¬ j < n + 1 by omega]

private theorem find (rs : List Row) (ord : Ordered rs) {r} (hr : r ∈ rs) :
    (rs.map Row.known).find? (·.1 == r.i) = some r.known := by
  have same : ∀ x ∈ rs, x.i = r.i → x = r := by
    exact fun x hx e => ord.unique hr hx e
  clear ord
  induction rs with
  | nil => simp at hr
  | cons x rs ih =>
    by_cases e : x.i = r.i
    · have := same x (by simp) e
      subst x; simp [Row.known]
    · have ne : r ≠ x := fun u => e (by rw [u])
      simp only [List.map_cons, List.find?_cons, Row.known, beq_false_of_ne e]
      exact ih (by simpa [ne] using hr) (fun y hy => same y (by simp [hy]))

private theorem use (rs) (ord : Ordered rs) {r} (hr : r ∈ rs) (s) :
    (Resolve.typeUse (resolver rs) r.use).run s = .ok (r.i, s) := by
  have lt := (List.getElem?_eq_some_iff.mp (ord.at hr)).1
  have hi : (resolver rs).types.resolve "type" (.id (Convert.typeName r.i)) = .ok r.i := by
    simp only [resolver, spacesEnv, Resolve.Space.resolve, tSpace_hits, lt, ↓reduceIte]; rfl
  simp only [Resolve.typeUse, Row.use, useT, hi, resolve_sig, Resolve.typeUse.liftM, StateT.run,
    StateT.bind, bind, StateT.lift, Except.bind, pure, Except.pure]
  simp [resolver, find rs ord hr, Row.known]; rfl

theorem decls (rs) (ord : Ordered rs) (s) :
    (Resolve.resolveDecls (resolver rs) (rs.map Row.use)).run s = .ok (rs.map Row.i, s) := by
  have go (xs : List Row) (hx : xs ⊆ rs) :
      (Resolve.resolveDecls (resolver rs) (xs.map Row.use)).run s = .ok (xs.map Row.i, s) := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      have u := use rs ord (hx List.mem_cons_self) s
      have v := ih (fun _ hy => hx (List.mem_cons_of_mem _ hy))
      simp only [Resolve.resolveDecls, StateT.run] at u v
      simp only [Resolve.resolveDecls, List.map_cons, List.mapM_cons, StateT.run, bind,
        StateT.bind, u, v, Except.bind]
      rfl
  exact go rs (by simp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
