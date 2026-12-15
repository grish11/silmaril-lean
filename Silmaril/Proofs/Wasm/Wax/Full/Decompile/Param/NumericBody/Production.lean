module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Reify.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody

open Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

variable {C : Context}

private theorem operands (args : List Operand)
    (h : ∀ a ∈ args, Reifies C a.term.flatten a.type a.term a.wax) :
    ∃ as : List (Reified C),
      as.flatMap (·.code) = Fold.flattenList (args.map Operand.term) ∧
      as.map (·.term) = args.map Operand.term ∧ as.map (·.wax) = args.map Operand.wax ∧
      as.map (fun a => Ty.num a.nt) = args.map (fun a => Ty.num a.type) := by
  induction args with
  | nil => exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons a args ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨as, code, terms, wax, types⟩ := ih h.2
    refine ⟨⟨_, _, _, _, h.1⟩ :: as, ?_⟩
    simp [Fold.flattenList, code, terms, wax, types]

theorem reifies {a} (h : Value C a) : Reifies C a.term.flatten a.type a.term a.wax := by
  induction h with
  | int t b => exact reifies_int C t b
  | float t b => exact reifies_float C t b
  | get k t slot => exact reifies_local C k.toNat k.1.isLt t slot
  | ibin t o _ _ types l r =>
    rw [types.1] at l
    rw [types.2] at r
    simp only [Operand.ibin, Fold.Term.flatten, Fold.flattenList, List.append_nil]
    exact reifies_bin o l r
  | fbin t o _ _ types l r =>
    rw [types.1] at l
    rw [types.2] at r
    simp only [Operand.fbin, Fold.Term.flatten, Fold.flattenList, List.append_nil]
    exact reifies_fbin o l r
  | call f t args target sig params result _ ih =>
    obtain ⟨as, code, terms, wax, types⟩ := operands args ih
    have call := reifies_call C f _ _ _ t target sig as (params.trans types.symm) result
    unfold callCode callTerm reifiedCallWax at call
    rw [code, terms, wax] at call
    exact call

private theorem packages {t xs ws} (h : Body C t xs ws) :
    ∃ (ss : List (ReifiedS C)) (e : Operand),
      Reifies C e.term.flatten t e.term e.wax ∧
      ss.flatMap (·.code) ++ e.term.flatten = Fold.flattenList xs ∧
      ss.map (·.term) ++ [e.term] = xs ∧
      ss.flatMap (fun s => s.pre ++ [s.wax]) ++ [e.wax] = ws ∧
      ss.flatMap (·.ws) = writes xs := by
  induction h with
  | @last a hv ht =>
    refine ⟨[], a, ht ▸ reifies hv, by simp [Fold.flattenList], rfl, rfl, ?_⟩
    cases hv <;> rfl
  | @put k a xs ws hv slot tail ih =>
    obtain ⟨ss, e, he, code, terms, wax, slots⟩ := ih
    have hs := reifiesS_set k slot (reifiesW_of_reifiesP (reifiesP_of_reifies (reifies hv)))
    let s : ReifiedS C := ⟨_, _, _, _, _, hs⟩
    refine ⟨s :: ss, e, he, ?_, ?_, ?_, ?_⟩
    · simp [s, Fold.flattenList, Fold.Term.flatten, Fold.withBodies,
        List.append_assoc, code]
    · simp [s, terms]; rfl
    · simp [s, wax]
    · simp [s, writes, slots]

theorem production {t xs ws} (h : Body C t xs ws) :
    (∀ S g rest, checkSeq atomC tyOkC C S false g (Fold.flattenList xs ++ rest) =
      withWrites (writes xs) (checkSeq atomC tyOkC C (S ++ [Ty.num t]) false g rest)) ∧
    Fold.fold Stack.oracle ⟨C, [], false⟩ (Fold.flattenList xs) = xs ∧
    ∀ tys depth, Convert.forest tys depth xs = .ok (ws, []) := by
  obtain ⟨ss, e, he, code, terms, wax, slots⟩ := packages h
  obtain ⟨check, fold, forest, conv⟩ :=
    forest_seq ss (reifiesW_of_reifiesP (reifiesP_of_reifies he))
  rw [code, slots, List.append_nil] at check
  rw [code] at fold
  rw [terms, List.append_nil, wax] at conv
  exact ⟨check, by rw [Fold.fold, fold, forest, terms], conv⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericBody
