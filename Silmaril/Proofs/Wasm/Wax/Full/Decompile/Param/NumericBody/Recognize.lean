module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

variable {C : Context}

private theorem combined {i args a} (ok : ∀ b ∈ args, Value C b)
    (h : combine C i args = some a) :
    Value C a ∧ a.term = .node i 0 (args.map Operand.term) [] := by
  rw [combine.eq_def] at h
  split at h
  · cases Option.some.inj h
    exact ⟨.int .., rfl⟩
  · cases Option.some.inj h
    exact ⟨.float .., rfl⟩
  · obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases Option.some.inj h
      exact ⟨.get _ _ hl, rfl⟩
    · contradiction
  · split at h
    · cases Option.some.inj h
      exact ⟨.ibin _ _ (ok _ (by simp)) (ok _ (by simp)) (by assumption), rfl⟩
    · contradiction
  · split at h
    · cases Option.some.inj h
      exact ⟨.fbin _ _ (ok _ (by simp)) (ok _ (by simp)) (by assumption), rfl⟩
    · contradiction
  · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps, rs⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · split at h
      · cases Option.some.inj h
        exact ⟨.call _ _ _ hd hs (by assumption) (by assumption) ok, rfl⟩
      · contradiction
    · contradiction
  · contradiction

mutual
private theorem inferred (x : Fold.Term) {a} (h : infer C x = some a) :
    Value C a ∧ a.term = x := by
  rcases x with ⟨i, _|_, xs, _|_⟩ <;> simp only [infer, reduceCtorEq] at h
  obtain ⟨args, hargs, ha⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hv, he⟩ := inferredArgs xs hargs
  rw [← he]
  exact combined hv ha
termination_by structural x

private theorem inferredArgs (xs : List Fold.Term) {args} (h : inferArgs C xs = some args) :
    (∀ a ∈ args, Value C a) ∧ args.map Operand.term = xs := by
  cases xs with
  | nil => cases Option.some.inj h; simp
  | cons x xs =>
    rw [inferArgs] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨va, ea⟩ := inferred x ha
    obtain ⟨vs, es⟩ := inferredArgs xs hs
    exact ⟨by simpa using And.intro va vs, by simp [ea, es]⟩
termination_by structural xs
end

private theorem inferList (args : List Operand)
    (h : ∀ a ∈ args, infer C a.term = some a) :
    inferArgs C (args.map Operand.term) = some args := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forall_mem_cons] at h
    simp [inferArgs, h.1, ih h.2]

private theorem inferValue {a} (h : Value C a) : infer C a.term = some a := by
  induction h with
  | int | float => rfl
  | get k t slot => simp [Operand.get, infer, inferArgs, combine, slot]
  | ibin t o _ _ types l r => simp [Operand.ibin, infer, inferArgs, l, r, combine, types]
  | fbin t o _ _ types l r => simp [Operand.fbin, infer, inferArgs, l, r, combine, types]
  | call f t args target sig params result _ ih =>
    simp [Operand.call, infer, inferList args ih, combine, target, sig, params, result]

theorem infer_iff {x a} : infer C x = some a ↔ Value C a ∧ a.term = x :=
  ⟨inferred x, fun ⟨h, e⟩ => e ▸ inferValue h⟩

theorem statements_iff {t xs ws} : statements C t xs = some ws ↔ Body C t xs ws := by
  constructor
  · intro h
    induction xs generalizing ws with
    | nil => contradiction
    | cons x xs ih =>
      rw [statements.eq_def] at h
      split at h
      · contradiction
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨a, ha, run⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hv, rfl⟩ := infer_iff.mp ha
        split at run
        · cases Option.some.inj run
          exact .last hv (by assumption)
        · contradiction
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        obtain ⟨a, ha, run⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hv, rfl⟩ := infer_iff.mp ha
        split at run
        · obtain ⟨_, hr, rfl⟩ := Option.map_eq_some_iff.mp run
          exact .put _ hv (by assumption) (ih hr)
        · contradiction
      · contradiction
  · intro h
    induction h with
    | last hv ht => simp [statements, inferValue hv, ht]
    | @put k a xs ws hv slot tail ih =>
      cases xs with
      | nil => cases tail
      | cons y ys => simp [statements, inferValue hv, slot, ih]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody
