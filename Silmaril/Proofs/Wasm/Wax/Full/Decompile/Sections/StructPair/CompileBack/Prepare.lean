module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Shape
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack.Loops

/-! The located rows survive splice expansion and flattening, and environment collection succeeds. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

open Lower

private abbrev Names := List (String × SubType)
private def entry (x : Binding) := (key x, x.desc.2)

private theorem singletonMap (bs : RecType) : bs.flatMap (fun y => [entry y]) = bs.map entry := by
  induction bs <;> simp_all

private theorem gather {α β γ : Type} (xs : List α) (f : α → List β) (g : α → γ)
    (z : List β × List γ) :
    xs.foldl (fun a x => (a.1 ++ f x, a.2 ++ [g x])) z =
      (z.1 ++ xs.flatMap f, z.2 ++ xs.map g) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih]

public theorem splices (xs : List Row) (hc : ∀ x ∈ xs, ∀ b ∈ x.1, Clean b.desc.2) :
    expandSplices (xs.map row) = .ok (xs.map row) := by
  simp only [expandSplices, List.forIn_map, row]
  rw [fold xs _ _ (fun (a : Names × Module Loc) x => (a.1 ++ x.1.map entry, a.2 ++ [row x]))]
  · rw [gather]; rfl
  · intro x hx a
    rw [fold x.1 _ _ (fun (b : Names × RecType) y => (b.1 ++ [entry y], b.2 ++ [y]))]
    · rw [gather x.1 (fun y => [entry y]) (fun y => y)]
      simp [row, singletonMap]
    · intro y hy b
      have ht := (hc x hx y hy).2.2.2
      rcases y with ⟨⟨n, ⟨t, u, f, d, e⟩⟩, l⟩
      cases t <;> try rfl
      rename_i fs
      cases fs with
      | nil => rfl
      | cons q qs =>
        have h : isSpliceField q = false := by simpa using (List.any_eq_false.mp ht.1 q (by simp))
        simp [h, entry, key]

public theorem flat (xs : List Row) : flattenConditionals (xs.map row) = xs.map row := by
  have h (acc : Module Loc) : flattenConditionalsRev (xs.map row) acc = (xs.map row).reverse ++ acc := by
    induction xs generalizing acc with
    | nil => simp [flattenConditionalsRev]
    | cons x xs ih =>
      simp [flattenConditionalsRev, row, flattenConditionalsLocatedRev, flattenConditionalsFieldRev, ih]
  simp [flattenConditionals, h]

public theorem env (xs : List Row) : ∃ t e, collectEnv (xs.map row) = .ok (t, e) := by
  simp only [collectEnv, List.forIn_map, row, List.forIn_nil, pure_bind,
    List.forIn_pure_yield_eq_foldl]
  have yieldIf (q : Prop) [Decidable q] (a b : List (List String)) :
      (if q then pure (.yield a) else pure (.yield b) : Except String (ForInStep _)) =
        pure (.yield (if q then a else b)) := by split <;> rfl
  split <;> simp only [yieldIf, List.forIn_pure_yield_eq_foldl, pure_bind] <;> exact ⟨_, _, rfl⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
