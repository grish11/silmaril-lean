module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Stack.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Input.StructPair.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Binary.Decode.NumericGroups

public theorem numeric_field (s : Signature) (i : Nat) :
    Convert.typeField i (coreSingle s) = .ok (Convert.L (.type_ (Decompile.StructPair.numeric s i))) := by
  simp [coreSingle, Convert.typeField, Convert.funcType, Convert.valType, List.mapM_map,
    Decompile.StructPair.numeric, Function.comp_def]
  rfl

private theorem bound (ss : List Signature) :
    ((ss.map coreSingle).map Convert.signatureBytesBound).sum = signaturesBound ss := by
  simp [coreSingle, Convert.signatureBytesBound, signaturesBound, Function.comp_def]

private theorem skip (ss : List Signature) (k : Nat) :
    ((ss.map coreSingle).zipIdx k).findSome? Convert.mutualSlot? = none := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.findSome?_cons]
    exact ih (k + 1)

public theorem pair_slot (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Convert.pairSlot? (coreModule pre post hs) = some pre.length := by
  have hn : pre.length + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (module_counts pre post hs).2.2
  have hc : 25 + ((coreModule pre post hs).types.map Convert.signatureBytesBound).sum =
      payloadBound pre post := by
    simp only [coreModule, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      bound, payloadBound, show Convert.signatureBytesBound (corePair pre.length hn) = 0 from rfl]
    omega
  have hp : Convert.mutualSlot? (corePair pre.length hn, pre.length) = some pre.length := by
    simp [Convert.mutualSlot?, Convert.pairTarget?, corePair, coreMember, Wasm.Idx.toNat]
  unfold Convert.pairSlot?
  rw [hc, decide_eq_true hs]
  simp only [coreModule, List.isEmpty_nil, Option.isNone_none, Bool.and_self, ↓reduceIte,
    List.zipIdx_append, List.length_map, Nat.zero_add, List.zipIdx_cons, List.findSome?_append,
    skip, List.findSome?_cons, hp]
  rfl

private abbrev Matches (n : Nat) (x : Wasm.RecType × Nat) (f : Located (ModuleField Loc)) :=
  Convert.sectionField (some n) x = .ok f

private def singles (ss : List Signature) (k : Nat) : Module Loc :=
  (ss.zipIdx k).map fun (s, i) => Convert.L (.type_ (Decompile.StructPair.numeric s i))

private theorem before (ss : List Signature) (k n : Nat) (h : k + ss.length ≤ n) :
    List.Forall₂ (Matches n) ((ss.map coreSingle).zipIdx k) (singles ss k) := by
  induction ss generalizing k with
  | nil => exact .nil
  | cons s ss ih =>
    simp only [List.length_cons] at h
    refine .cons ?_ (ih (k + 1) (by omega))
    simpa [Matches, Convert.sectionField, show k ≠ n by omega, show k < n by omega]
      using numeric_field s k

private theorem after (ss : List Signature) (k n : Nat) (h : n < k) :
    List.Forall₂ (Matches n) ((ss.map coreSingle).zipIdx k) (singles ss (k + 1)) := by
  induction ss generalizing k with
  | nil => exact .nil
  | cons s ss ih =>
    refine .cons ?_ (ih (k + 1) (by omega))
    simpa [Matches, Convert.sectionField, show k ≠ n by omega, show ¬ k < n by omega]
      using numeric_field s (k + 1)

public theorem conversion (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Convert.decompile (coreModule pre post hs) = .ok (Decompile.StructPair.ast pre post) ∧
    Convert.decompileBytes (typesBytes pre post) = .ok (Decompile.StructPair.ast pre post) := by
  rw [Sections.decompileBytes_eq, core_decode pre post hs]
  suffices h : Convert.decompile (coreModule pre post hs) = .ok (Decompile.StructPair.ast pre post) from ⟨h, h⟩
  apply Sections.decompile_iff.mpr
  have hv : Wasm.Validation.ModuleValid (coreModule pre post hs) := ⟨_, core_valid pre post hs⟩
  obtain ⟨bs, hb, hflat⟩ := Stack.foldModule_of_valid hv
  have he : ExportOrder.ExportsInFieldOrder (coreModule pre post hs) := by
    simp [ExportOrder.ExportsInFieldOrder, Convert.loweredExports, coreModule]
  refine ⟨⟨hv, he, by simp [coreModule], rfl, rfl, rfl, rfl⟩, bs, hb, hflat,
    Decompile.StructPair.ast pre post, [], [], [], ?_, .nil, .nil, by simp [coreModule], by simp [coreModule]⟩
  rw [pair_slot pre post hs]
  simp only [coreModule, List.zipIdx_append, Nat.zero_add, List.length_map, List.zipIdx_cons,
    Decompile.StructPair.ast, Decompile.StructPair.groups, List.map_append, List.map_cons,
    List.map_map, Function.comp_def]
  refine List.rel_append (before pre 0 pre.length (by omega))
    (.cons ?_ (after post (pre.length + 1) pre.length (by omega)))
  simp [Matches, Convert.sectionField, Decompile.StructPair.pair]
  rfl

private theorem target_eq {s : Wasm.SubType} {k : Nat} (h : Convert.pairTarget? s = some k) :
    ∃ i : Wasm.TypeIdx, i.toNat = k ∧ s = coreMember i := by
  unfold Convert.pairTarget? at h
  split at h
  · exact ⟨_, Option.some.inj h, rfl⟩
  · cases h

private theorem mutual_eq {x : Wasm.RecType × Nat} {i : Nat} (h : Convert.mutualSlot? x = some i) :
    x.2 = i ∧ ∃ hi, x.1 = corePair i hi := by
  unfold Convert.mutualSlot? at h
  split at h
  · split at h
    · rename_i hab
      cases Option.some.inj h
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨a, ha, rfl⟩ := target_eq hab.1
      obtain ⟨b, hb, rfl⟩ := target_eq hab.2
      rcases a with ⟨⟨_, hlt⟩⟩
      rcases b with ⟨⟨_, _⟩⟩
      simp only [Wasm.Idx.toNat] at ha hb
      subst_vars
      exact ⟨rfl, hlt, rfl⟩
    · cases h
  · cases h

public theorem only_pair {m : Wasm.Module} {d : Module Loc} (h : Convert.decompile m = .ok d)
    {x : Wasm.RecType × Nat} (hx : x ∈ m.types.zipIdx) (hn : ¬ Sections.TypeGroup x.1) :
    m = { types := m.types } ∧ 25 + (m.types.map Convert.signatureBytesBound).sum < 2 ^ 32 ∧
      (∃ hi, x.1 = corePair x.2 hi) ∧
      ∀ y ∈ m.types.zipIdx, y.2 ≠ x.2 → Sections.TypeGroup y.1 := by
  have hall := (Sections.admissible_iff.mp ⟨d, h⟩).2.1
  have hp := (hall x hx).resolve_right hn
  have others : ∀ y ∈ m.types.zipIdx, y.2 ≠ x.2 → Sections.TypeGroup y.1 := by
    intro y hy hne
    exact (hall y hy).resolve_left (fun h' => hne (Option.some.inj (h'.symm.trans hp)))
  unfold Convert.pairSlot? at hp
  split at hp
  · rename_i hm
    obtain ⟨z, hz, hg⟩ := List.exists_of_findSome?_eq_some hp
    obtain ⟨hidx, hi, hg⟩ := mutual_eq hg
    rw [List.mem_zipIdx_iff_getElem?] at hx hz
    rw [hidx, hx, Option.some.injEq] at hz
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none, decide_eq_true_eq] at hm
    refine ⟨?_, hm.2, ⟨hi, hz.trans hg⟩, others⟩
    cases m
    simp_all
  · cases hp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair
