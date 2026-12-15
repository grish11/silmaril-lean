module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyTypes

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many

open Silmaril.Wasm.Wax.Full Decompile Decompile.Param

def Resolved (rs : List Row) (u : Row → List Target.TInstr) (v : Row → List Target.BInstr) :=
  ∀ r ∈ rs, ResolvesBodyC rs.length r.F.slots.length (u r) (v r)

def Row.code (v : Row → List Target.BInstr) (r : Row) : Target.Code := ⟨r.F.locals.map bval, v r⟩
def Row.exp (r : Row) : Target.Export := ⟨r.name, .func, r.i⟩

def resolved (rs : List Row) (v : Row → List Target.BInstr) : Target.Module :=
  { types := rs.map Row.group, functions := rs.map Row.i, exports := rs.map Row.exp,
    code := rs.map (Row.code v) }

variable {rs : List Row} {u : Row → List Target.TInstr} {v : Row → List Target.BInstr}

theorem sugar (h : Resolved rs u v) : SugarExpand.expandChecked (text rs u) = .ok (text rs u) := by
  have ok (f) (hf : f ∈ (text rs u).fields) :
      SugarExpand.check.checkField f = .ok () ∧ SugarExpand.field f = f := by
    simp only [text, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨r, _, rfl⟩ | ⟨r, hr, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp only [Row.fnOut, funcT, SugarExpand.check.checkField, (h r hr).check,
        SugarExpand.field, (h r hr).sugar, and_self]
  have go (xs : List Target.Text.ModuleField) (hx : xs ⊆ (text rs u).fields) :
      SugarExpand.check.checkFields xs = .ok () ∧ xs.map SugarExpand.field = xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons f xs ih =>
      obtain ⟨a, b⟩ := ok f (hx List.mem_cons_self)
      obtain ⟨c, d⟩ := ih (fun _ hy => hx (List.mem_cons_of_mem _ hy))
      simp only [SugarExpand.check.checkFields, List.map_cons, a, b, c, d]; exact ⟨rfl, True.intro⟩
  obtain ⟨a, b⟩ := go (text rs u).fields (by simp)
  simp only [SugarExpand.expandChecked, SugarExpand.check, a, SugarExpand.expand, b]; rfl

private def addRef (b : List Target.TIdx × List Target.TIdx × Nat) (r : Row) :=
  (b.1, b.2.1 ++ [.id (Convert.funcName r.i)], b.2.2 + 1)

theorem prepared (h : Resolved rs u v) : Resolve.prepared {} (text rs u) = text rs u := by
  have fst (xs : List Row) (b) : (xs.foldl addRef b).1 = b.1 := by
    induction xs generalizing b <;> simp_all [addRef]
  simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, text]
  rw [ite_eq_right_of_eq_false _ _ (by simp [Row.typeOut, Row.fnOut, funcT, typeT])]
  rw [loops rs _ _ (fun b _ => b) addRef _ _ (fun _ _ _ => rfl) ?fn]
  · simp only [pure_bind, keep, fst]; rfl
  · intro r hr b
    simp only [Row.fnOut, funcT, Resolve.fieldImports, List.forIn_nil, (h r hr).refFuncs, List.append_nil]
    rfl

abbrev Counts := List (Target.ExternKind × Nat)
def addExport (b : List Target.Export × Counts) (r : Row) :=
  (b.1 ++ [⟨r.name, .func, Resolve.count b.2 .func⟩], Resolve.bump b.2 .func)

theorem exports (ord : Ordered rs) :
    (rs.foldl addExport ([], [])).1 = rs.map Row.exp := by
  have go (xs : List Row) (b : List Target.Export × Counts)
      (hx : xs.map Row.i = List.range' (Resolve.count b.2 .func) xs.length) :
      (xs.foldl addExport b).1 = b.1 ++ xs.map Row.exp := by
    induction xs generalizing b with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hx
      rw [List.foldl_cons, ih _ (by simpa [addExport, Resolve.count, Resolve.bump] using hx.2)]
      simp [addExport, Row.exp, hx.1]
  exact go rs ([], []) (by simpa [Resolve.count, Ordered, List.range_eq_range'] using ord)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many
