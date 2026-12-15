module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.Production
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody.Recognize
import Silmaril.Wasm.Wax.Full.Decompile.Fold.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

theorem read_iff {C t code xs ws} :
    read C t code = some (xs, ws) ↔ Body C t xs ws ∧ Fold.flattenList xs = code := by
  constructor
  · intro h
    obtain ⟨_, run, eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨statements_iff.mp run, Fold.flatten_fold ..⟩
  · rintro ⟨ok, rfl⟩
    simp only [Param.NumericBody.read, (production ok).2.1, statements_iff.mpr ok, Option.map_some]

private theorem lookup {α β : Type} {g : α → Option β} {xs ys a} {n : Nat}
    (h : List.mapM g xs = some ys) (atIndex : xs[n]? = some a) :
    ∃ b, g a = some b ∧ ys[n]? = some b := by
  induction xs generalizing ys n with
  | nil => simp at atIndex
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hs, rfl⟩ := h
    cases n with
    | zero => cases Option.some.inj atIndex; exact ⟨y, hy, rfl⟩
    | succ n => exact ih (n := n) (ys := ys) hs atIndex

private theorem initial {M f s} (h : Stack.funcState? M f = some s) :
    s = ⟨s.ctx, [], false⟩ := by
  unfold Stack.funcState? at h
  obtain ⟨d, _, run⟩ := Option.bind_eq_some_iff.mp h
  split at run
  · obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.mp run
    cases Option.some.inj e
    rfl
  · contradiction

theorem readFunc_of_valid {m n f} (valid : ModuleValid m) (atIndex : m.funcs[n]? = some f) :
    ∃ M C forests, Stack.moduleContext? m = some M ∧
      Stack.funcState? M f = some ⟨C, [], false⟩ ∧
      Stack.foldModule? m = some forests ∧
      forests[n]? = some (Fold.fold Stack.oracle ⟨C, [], false⟩ f.body) ∧
      ∀ xs ws, readFunc m n = some (xs, ws) ↔
        ∃ t, C.return_ = some [Ty.num t] ∧ Body C t xs ws ∧ Fold.flattenList xs = f.body := by
  obtain ⟨forests, folded, _⟩ := Stack.foldModule_of_valid valid
  obtain ⟨M, hm, runs⟩ := Option.bind_eq_some_iff.mp folded
  obtain ⟨ts, hf, ht⟩ := lookup runs atIndex
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hf
  rw [initial hs] at ht hs
  refine ⟨M, s.ctx, forests, hm, hs, folded, ht, ?_⟩
  intro xs ws
  simp only [readFunc, atIndex, hm, hs, Option.bind_eq_bind, Option.bind_some]
  constructor
  · intro h
    split at h
    · exact ⟨_, by assumption, read_iff.mp h⟩
    · contradiction
  · rintro ⟨t, ret, ok⟩
    rw [ret]
    exact read_iff.mpr ok

theorem readFunc_sound {m n xs ws} (valid : ModuleValid m) (h : readFunc m n = some (xs, ws)) :
    ∃ f forests, m.funcs[n]? = some f ∧ Fold.flattenList xs = f.body ∧
      Stack.foldModule? m = some forests ∧ forests[n]? = some xs ∧
      Convert.forest m.typeDefinitions 1 xs = .ok (ws, []) := by
  obtain ⟨f, hf, _⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, forests, _, _, folded, pos, exactRead⟩ := readFunc_of_valid valid hf
  obtain ⟨_, _, body, eq⟩ := (exactRead xs ws).mp h
  obtain ⟨_, same, conv⟩ := production body
  rw [← eq, same] at pos
  exact ⟨f, forests, hf, eq, folded, pos, conv _ _⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody
