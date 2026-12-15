module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyFolds

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

private abbrev Types := List (String × SubType)
private def addType (b : Types × Elab.ModuleEnv) (r : Row) :=
  (b.1 ++ [(Convert.typeName r.i, subAt r.F.result r.T)], b.2)

private def addFunc (b : Types × Elab.ModuleEnv) (r : Row) :=
  (b.1, { b.2 with functions := b.2.functions ++ [r.sig] })

private theorem types (rs : List Row) (b) : rs.foldl addType b =
    (b.1 ++ rs.map (fun r => (Convert.typeName r.i, subAt r.F.result r.T)), b.2) := by
  induction rs generalizing b <;> simp_all [addType]

private theorem functions (rs : List Row) (b) :
    rs.foldl addFunc b = (b.1, { b.2 with functions := b.2.functions ++ rs.map Row.sig }) := by
  induction rs generalizing b <;> simp_all [addFunc]

private theorem finish {α β : Type} (xs : List α) (b : β) (step : α → β → Except String (ForInStep β))
    (h : ∀ x s, ∃ s', step x s = .ok (.yield s')) : ∃ v, forIn xs b step = .ok v := by
  induction xs generalizing b with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨s, e⟩ := h x b
    rw [List.forIn_cons, e]
    exact ih s

theorem collect (rs : List Row) : ∃ ts E, Lower.collectEnv (located rs) = .ok (ts, E) ∧
    E.globals = [] ∧ E.functions = rs.map Row.sig ∧ E.elems = [] ∧
      ts.filterMap (fun (n, st) => st.describes.map fun d => (n, d.desc)) = [] := by
  unfold Lower.collectEnv located
  dsimp only
  rw [loops rs _ _ addType (fun b _ => b) _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [keep, pure_bind, types]
  rw [loops rs _ _ (fun b _ => b) addFunc _ _ (fun _ _ _ => rfl) ?fn]
  case fn =>
    intro r _ b
    simp only [Row.fnField, fnAt, List.forIn_nil, pure_bind, ok_bind, Lower.funcSigOf, Lower.sigOf, r.fn.types]
    rfl
  simp only [keep, functions, pure_bind, List.nil_append]
  split
  all_goals
    generalize eq : forIn (m := Except String) (_ : Types) ([] : List (List String)) _ = ys
    have ex : ∃ s, ys = .ok s := by
      rw [← eq]
      apply finish
      rintro ⟨n, t⟩ ss
      dsimp only; split <;> exact ⟨_, rfl⟩
    obtain ⟨_, rfl⟩ := ex
    refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
    simp [subAt, Lower.stringType]

def fields (rs : List Row) (ts : List (String × SubType)) (E : Elab.ModuleEnv) : Lower.FieldCtx :=
  let m := located rs
  let cfgOf := fun run => Elab.configWith (Lower.funcRefsOf run false) false
  let reuse := Lower.Reuse.top m []
  { types := ts, env0 := E, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith {}, info := { Lower.typeInfo ts with remap := reuse.remap },
    opts := {}, module_ := m, selection := fun _ => none, reuse, scopeImports := [], run := 0 }

theorem remap (rs ts E x) : (fields rs ts E).info.remap x = x := by
  unfold fields Lower.Reuse.remap
  dsimp only; split <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
