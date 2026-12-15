module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Environment

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops
open GuardedLoops.Slots
open Lower

theorem suff (r : Nat) : name (2 + r) = suffix (2 + r) := by rw [Nat.add_comm]; rfl

private theorem pref (i : Nat) : (suffix i).toList.take 2 = ['n', '_'] := by
  simp [suffix, String.toList_append]; rfl

private theorem inj {a b : Nat} (h : suffix a = suffix b) : a = b := by
  have e := congrArg String.toList h
  simp only [suffix, String.toList_append] at e
  have eq := List.append_cancel_left e
  simp only [toString, Nat.toList_repr] at eq
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), eq]

private theorem distinct (i : Nat) : suffix i ≠ "n" ∧ suffix i ≠ "k" := by
  have h := pref i
  constructor <;> intro e <;> rw [e] at h <;> contradiction

theorem nameInj {i j : Nat} (h : name i = name j) : i = j := by
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [name] at h
  all_goals first | rfl | contradiction | exact inj h |
    exact ((distinct _).1 h).elim | exact ((distinct _).2 h).elim |
    exact ((distinct _).1 h.symm).elim | exact ((distinct _).2 h.symm).elim

private theorem unused (r i : Nat) (hi : 2 + r ≤ i) : (pool r).existing.lookup (suffix i) = none := by
  induction r with
  | zero =>
    have h : ((pool 0).existing.all (fun p => p.1.toList.take 2 != ['n', '_'])) = true := by cbv
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    have := List.all_eq_true.mp h p hp
    simp only [bne_iff_ne] at *
    exact fun e => this (e ▸ pref i)
  | succ r ih =>
    have ne : suffix i ≠ suffix (2 + r) := fun h => by have := inj h; omega
    simp [pool, List.lookup_cons, beq_eq_false_iff_ne.mpr ne,
      beq_eq_false_iff_ne.mpr (distinct i).1, ih (by omega)]

theorem allocate (r : Nat) : (pool r).add "n" = (name (2 + r), pool (r + 1)) := by
  have h : (pool r).existing.lookup "n" = some (1 + r) := by
    cases r with
    | zero => cbv
    | succ r => simp [pool, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm (distinct _).1)]; omega
  rw [Namespace.add, h]
  simp only [Namespace.addIndexed, Namespace.addIndexed.go, show 1 + r + 1 = 2 + r by omega]
  rw [show s!"{"n"}_{2 + r}" = suffix (2 + r) from rfl, unused r _ (by omega), suff]
  rfl

theorem space_eq (r : Nat) :
    ([some "n", some "k"] ++ (decls r).map Prod.fst).toArray = space r := by
  rw [space, List.range_add, List.map_append, List.map_map, decls, List.map_map]
  rfl

theorem zipSpace (r : Nat) :
    (space r).toList.zipIdx = (List.range (2 + r)).map (fun j => (some (name j), j)) := by
  apply List.ext_getElem <;> simp [space]

theorem atSlot (r i : Nat) (hi : i < 2 + r) :
    (space r).resolve "local" (ref i) = .ok i := by
  have hf : ((fun x => x.1 == some (name i)) ∘ fun j => (some (name j), j)) =
      fun j => decide (j = i) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · have ne : name j ≠ name i := fun e => h (nameInj e)
      simp [h, ne]
  unfold Resolve.Space.resolve ref
  dsimp only
  rw [zipSpace, List.filter_map, List.map_map, hf, List.filter_eq,
    List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hi)]
  rfl

open Resolve

theorem localTypes (r : Nat) (e : Env) :
    (decls r).mapM (fun (_, t) => valType e t) = .ok (List.replicate r .i32) := by
  have aux (is : List Nat) :
      (is.map (fun i => (some (name (2 + i)), Target.ValType.i32))).mapM (fun (_, t) => valType e t) =
        .ok (List.replicate is.length .i32) := by
    induction is with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, List.mapM_cons, ih, List.length_cons, List.replicate_succ]
      rfl
  simpa only [decls, List.length_range] using aux (List.range r)

theorem localsNamed (r : Nat) : Resolve.named (space r) = localNames r := by
  simp [Resolve.named, localNames, zipSpace]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Slots
