module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.StructMember.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Decompile.Convert (typeName numType)
open Binary.Decode.NumericGroups

private abbrev Group := Target.RecType Target.TIdx String

private def named (i : Nat) := some (typeName i)

private def field (i : Nat) : Target.SubType Target.TIdx String :=
  { typ := .struct #[(some "next", ⟨false, .value (.ref ⟨true, .type (.id (typeName i))⟩)⟩)],
    final := true, supertype := none }

private def two (n : Nat) : Group := #[(named n, field (n + 1)), (named (n + 1), field n)]

private def tv (t : Wasm.NumType) := Lower.valType id (numType t)

private def one (s : Signature) (i : Nat) : Group :=
  #[(named i, { typ := .func ⟨(s.params.map (fun t => (none, tv t))).toArray,
                                (s.results.map tv).toArray⟩,
                final := true, supertype := none })]

private def run (ss : List Signature) (k : Nat) :=
  (ss.zipIdx k).map (fun (s, i) => one s i)

private def table (pre post : List Signature) :=
  run pre 0 ++ two pre.length :: run post (pre.length + 2)

private theorem lower_one (s : Signature) (i : Nat) :
    Lower.recType id (numeric s i) = .ok (one s i) := by
  simp [Lower.recType, numeric, Lower.subType, Lower.funcType, Decompile.Convert.L,
    Located.noLoc, Function.comp_def, tv, one, named, Decompile.Convert.ident]
  rfl

private theorem lower_two (n : Nat) : Lower.recType id (pair n) = .ok (two n) := by
  rfl

private theorem lower_run (ss : List Signature) (k : Nat) :
    ((ss.zipIdx k).map (fun (s, i) => numeric s i)).mapM (Lower.recType id) = .ok (run ss k) := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.mapM_cons, lower_one, ih, run]
    rfl

private theorem lower (pre post : List Signature) :
    (groups pre post).mapM (Lower.recType id) = .ok (table pre post) := by
  simp only [groups, List.mapM_append, List.mapM_cons, lower_two, lower_run, table]
  rfl

private def names (r : Group) := r.toList.map Prod.fst

private theorem names_run (ss : List Signature) (k : Nat) :
    (run ss k).flatMap names = (List.range' k ss.length).map named := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [run, List.zipIdx_cons, List.map_cons, List.flatMap_cons, List.length_cons,
      List.range'_succ]
    exact congrArg (named k :: ·) (ih (k + 1))

private theorem names_table (pre post : List Signature) :
    (table pre post).flatMap names = (List.range (pre.length + 2 + post.length)).map named := by
  rw [table, List.flatMap_append, List.flatMap_cons, names_run, names_run,
    show names (two pre.length) = (List.range' pre.length 2).map named from rfl,
    ← List.map_append, ← List.map_append, List.range_eq_range']
  rw [List.range'_append_1, Nat.add_assoc]
  simpa using congrArg (List.map named)
    (List.range'_append_1 (s := 0) (m := pre.length) (n := 2 + post.length))

private theorem typeName_inj {a b : Nat} (h : typeName a = typeName b) : a = b := by
  have hd := congrArg String.toList h
  simp [typeName, toString, Nat.toList_repr] at hd
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), hd]

public theorem resolve_typeName (sp : Resolve.Space) (N i : Nat)
    (h : sp.toList = (List.range N).map (some ∘ typeName)) (hi : i < N) :
    sp.resolve "type" (.id (typeName i)) = .ok i := by
  rw [Resolve.StructMember.resolve_iff]
  intro k
  rw [← Array.getElem?_toList, h, List.getElem?_map]
  by_cases hk : k < N
  · rw [List.getElem?_range hk]
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    exact ⟨typeName_inj, congrArg typeName⟩
  · simp [List.getElem?_eq_none (l := List.range N) (i := k) (by simpa using hk)]
    omega

private def erase (env : Resolve.Env) (r : Group) : Except String Target.BRecType :=
  r.mapM fun (_, s) => do pure (none, ← Resolve.explicitTypes.subType env s)

private theorem resolve_num (env : Resolve.Env) (t : Wasm.NumType) :
    Resolve.valType env (tv t) = pure (value t) := by
  cases t with
  | int t => cases t <;> rfl
  | float t => cases t <;> rfl

private theorem erase_one (env : Resolve.Env) (s : Signature) (i : Nat) :
    erase env (one s i) = .ok (single s) := by
  simp [erase, one, Resolve.explicitTypes.subType, Resolve.funcType, resolve_num,
    single, Binary.MultiFnFrame.shellRec, Function.comp_def]
  rfl

private theorem erase_member (env : Resolve.Env) (i : Nat)
    (h : env.types.resolve "type" (.id (typeName i)) = .ok i) :
    Resolve.explicitTypes.subType env (field i) = .ok (Validate.StructPair.member i) := by
  simp [Resolve.explicitTypes.subType, field, Resolve.explicitTypes.fieldType, Resolve.valType,
    Resolve.valTypeFuel, Resolve.refType, Resolve.heapType, h, Validate.StructPair.member]

private theorem erase_two (env : Resolve.Env) (n : Nat)
    (h : env.types.resolve "type" (.id (typeName n)) = .ok n)
    (h' : env.types.resolve "type" (.id (typeName (n + 1))) = .ok (n + 1)) :
    erase env (two n) = .ok (Validate.StructPair.group (n + 1) n) := by
  simp [erase, two, erase_member env n h, erase_member env (n + 1) h', Validate.StructPair.group]
  rfl

private theorem erase_run (env : Resolve.Env) (ss : List Signature) (k : Nat) :
    (run ss k).mapM (erase env) = .ok (ss.map single) := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    change (one s k :: run ss (k + 1)).mapM (erase env) = _
    rw [List.mapM_cons, erase_one, ih]
    rfl

-- Both passes traverse the same fields. Project the type slots in the first
-- pass and the anonymous groups in the second, leaving the function maps free.
private theorem spaces (rs : List Group) :
    ∃ env, Resolve.spaces (rs.map .types) = .ok env ∧ env.types.toList = rs.flatMap names := by
  unfold Resolve.spaces
  simp only [List.forIn_map, Resolve.fieldImports, List.forIn_nil, pure_bind,
    List.forIn_pure_yield_eq_foldl, bind_pure]
  refine ⟨_, rfl, ?_⟩
  have fold (step : Resolve.Env → Group → Resolve.Env)
      (h : ∀ e r, (step e r).types.toList = e.types.toList ++ names r)
      (xs : List Group) (e : Resolve.Env) :
      (xs.foldl step e).types.toList = e.types.toList ++ xs.flatMap names := by
    induction xs generalizing e with
    | nil => simp
    | cons r xs ih => simp only [List.foldl_cons, ih, h, List.flatMap_cons, List.append_assoc]
  rw [fold]
  · rfl
  · intro e r
    simp [names]

private abbrev Fns := List (Nat × Target.BFuncType)
private abbrev Acc := List Target.BRecType × Fns × Fns × Nat

private theorem collect (env : Resolve.Env) (step : Group → Acc → Except String (ForInStep Acc))
    (h : ∀ r g a, erase env r = .ok g →
      ∃ b, step r a = .ok (.yield b) ∧ b.1 = a.1 ++ [g])
    (rs : List Group) (gs : List Target.BRecType) (a : Acc) (he : rs.mapM (erase env) = .ok gs) :
    ∃ b, forIn rs a step = .ok b ∧ b.1 = a.1 ++ gs := by
  induction rs generalizing gs a with
  | nil => cases he; exact ⟨a, rfl, by simp⟩
  | cons r rs ih =>
    rw [List.mapM_cons] at he
    cases hr : erase env r with
    | error e => simp [hr, bind, Except.bind] at he
    | ok g =>
      cases ht : rs.mapM (erase env) with
      | error e => simp [hr, ht, bind, Except.bind] at he
      | ok ts =>
        simp only [hr, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at he
        obtain ⟨b, hb, hbg⟩ := h r g a hr
        obtain ⟨c, hc, hcg⟩ := ih ts b ht
        refine ⟨c, ?_, by simp [hcg, hbg, ← he]⟩
        rw [List.forIn_cons, hb]
        exact hc

private theorem forIn_ok {α β : Type} (xs : List α) (a : β)
    (step : α → β → Except String (ForInStep β))
    (h : ∀ x b, ∃ c, step x b = .ok (.yield c)) :
    ∃ b, forIn xs a step = .ok b := by
  induction xs generalizing a with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb⟩ := h x a
    rw [List.forIn_cons, hb]
    exact ih b

private theorem explicit (env : Resolve.Env) (rs : List Group) (gs : List Target.BRecType)
    (he : rs.mapM (erase env) = .ok gs) :
    ∃ fs es, Resolve.explicitTypes env (rs.map .types) = .ok (gs, fs, es) := by
  unfold Resolve.explicitTypes
  simp only [List.forIn_map]
  generalize hf : forIn (m := Except String) rs (_ : Acc) _ = result
  obtain ⟨a, ha, hag⟩ : ∃ a : Acc, result = .ok a ∧ a.1 = gs := by
    rw [← hf]
    refine collect env _ ?_ rs gs ([], [], [], 0) he
    intro r g a hg
    change erase env r = pure g at hg
    unfold erase at hg
    simp only [hg, pure_bind]
    generalize hj : forIn (m := Except String) g.toList.zipIdx (_ : Fns × Fns) _ = inner
    obtain ⟨b, hb⟩ : ∃ b, inner = .ok b := by
      rw [← hj]
      apply forIn_ok
      rintro ⟨⟨_, s⟩, i⟩ c
      dsimp
      split
      · split <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hb]
    exact ⟨_, rfl, rfl⟩
  rw [ha, ← hag]
  exact ⟨_, _, rfl⟩

public theorem name_erasure (pre post : List Signature) :
    ∃ rs env funcs eligible,
      (groups pre post).mapM (Lower.recType id) = .ok rs ∧
      Resolve.spaces (rs.map .types) = .ok env ∧
      env.types.toList = (List.range (pre.length + 2 + post.length)).map (some ∘ typeName) ∧
      (∀ i < pre.length + 2 + post.length,
        env.types.resolve "type" (.id (typeName i)) = .ok i) ∧
      Resolve.explicitTypes env (rs.map .types) = .ok ((typesModule pre post).types, funcs, eligible) := by
  obtain ⟨env, henv, hn⟩ := spaces (table pre post)
  rw [names_table] at hn
  have hi := fun i => resolve_typeName env.types _ i hn
  have ht := erase_two env pre.length (hi _ (by omega)) (hi _ (by omega))
  have he : (table pre post).mapM (erase env) = .ok (typesModule pre post).types := by
    simp only [table, List.mapM_append, List.mapM_cons, erase_run, ht]
    rfl
  obtain ⟨fs, es, hs⟩ := explicit env _ _ he
  exact ⟨_, env, fs, es, lower pre post, henv, hn, hi, hs⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair
