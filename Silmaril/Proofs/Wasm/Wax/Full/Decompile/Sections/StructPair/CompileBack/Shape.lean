module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Thms

@[expose] public section

/-! Recover the located rows, guard conditions and distinct type keys from the normalized AST. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups

open Lower.Check
open Decompile.Convert (typeName)

abbrev Row := RecType × Loc
def row (x : Row) : Located (ModuleField Loc) := ⟨.type_ x.1, x.2⟩
def norm (x : Row) := relocRecType Loc.dummy x.1

theorem rows {p : Module Loc} {gs : List RecType}
    (h : relocModule Loc.dummy p = gs.map (fun r => Decompile.Convert.L (.type_ r))) :
    ∃ xs : List Row, p = xs.map row ∧ xs.map norm = gs := by
  induction p generalizing gs with
  | nil => cases gs <;> simp_all [relocModule, relocLocatedFields]
  | cons f p ih =>
    cases gs with
    | nil => simp [relocModule, relocLocatedFields] at h
    | cons g gs =>
      obtain ⟨hf, ht⟩ := List.cons.inj h
      obtain ⟨xs, rfl, hn⟩ := ih ht
      rcases f with ⟨d, l⟩
      have hd := congrArg Located.desc hf
      cases d <;> simp [relocLocatedField, relocField, Decompile.Convert.L, Located.noLoc] at hd
      rename_i r
      exact ⟨(r,l) :: xs, rfl, by simp [norm, hd, hn]⟩

abbrev Binding := Located (Ident × SubType)
def key (b : Binding) := b.desc.1.desc
def keys (r : RecType) := r.map key

def storageExact : StorageType → Bool
  | .value v => valUsesExact v
  | _ => false

def fieldExact (f : Located (Ident × FieldType)) := storageExact f.desc.2.typ

def Clean (s : SubType) : Prop :=
  s.supertype = none ∧ s.descriptor = none ∧ s.describes = none ∧
    match s.typ with
    | .func f => (∀ p ∈ f.params, p.desc.1 = none) ∧ funcUsesExact f = false
    | .struct fs => fs.any isSpliceField = false ∧ fs.any fieldExact = false
    | _ => False

private theorem exact_reloc (v : ValType) :
    valUsesExact (relocValType Loc.dummy v) = valUsesExact v := by
  cases v <;> try rfl
  rename_i r
  rcases r with ⟨b, h⟩
  cases h <;> rfl

private theorem field_reloc (t : StorageType) :
    storageExact (relocStorageType Loc.dummy t) = storageExact t := by
  cases t <;> simp [storageExact, relocStorageType, exact_reloc]

private theorem clean_reloc (s : SubType) : Clean (relocSubType Loc.dummy s) → Clean s := by
  rcases s with ⟨t, u, f, d, e⟩
  cases t <;> simp [Clean, relocSubType, relocCompType, relocFuncType, funcUsesExact,
    List.any_map, Function.comp_def, exact_reloc, isSpliceField, relocIdent, fieldExact,
    relocFieldType, field_reloc]

private theorem num_exact (t : Wasm.NumType) : valUsesExact (Decompile.Convert.numType t) = false := by
  rcases t with ⟨_ | _⟩ | ⟨_ | _⟩ <;> rfl

private theorem clean_numeric (s : Signature) (i : Nat) : ∀ b ∈ numeric s i, Clean b.desc.2 := by
  simp [Clean, numeric, Decompile.Convert.L, Located.noLoc, funcUsesExact, num_exact]

private theorem clean_pair (i : Nat) : ∀ b ∈ pair i, Clean b.desc.2 := by
  simp [Clean, pair, Decompile.Convert.structPair, Decompile.Convert.pairMember, Decompile.Convert.L,
    Located.noLoc, Decompile.Convert.ident, isSpliceField, spliceFieldName, fieldExact, storageExact, valUsesExact]

theorem clean_rows {xs : List Row} {pre post : List Signature} (hn : xs.map norm = groups pre post) :
    ∀ x ∈ xs, ∀ b ∈ x.1, Clean b.desc.2 := by
  intro x hx b hb
  have hg : norm x ∈ groups pre post := hn ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
  have h : ∀ y ∈ norm x, Clean y.desc.2 := by
    simp only [groups, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with ⟨⟨s, i⟩, _, he⟩ | he | ⟨⟨s, i⟩, _, he⟩
    · rw [← he]; exact clean_numeric s i
    · rw [he]; exact clean_pair _
    · rw [← he]; exact clean_numeric s i
  apply clean_reloc
  exact h _ (List.mem_map.mpr ⟨b, hb, rfl⟩)

private theorem run_keys (ss : List Signature) (k : Nat) :
    ((ss.zipIdx k).map (fun (s, i) => numeric s i)).flatMap keys =
      (List.range' k ss.length).map typeName := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, List.length_cons, List.range'_succ]
    exact congrArg (typeName k :: ·) (ih (k + 1))

theorem all_keys {xs : List Row} {pre post : List Signature} (hn : xs.map norm = groups pre post) :
    (xs.map Prod.fst).flatMap keys = (List.range (pre.length + 2 + post.length)).map typeName := by
  have he : (xs.map Prod.fst).flatMap keys = (xs.map norm).flatMap keys := by
    simp [List.flatMap_map, norm, keys, key, relocRecType, relocIdent, Function.comp_def]
    rfl
  rw [he, hn, groups, List.flatMap_append, List.flatMap_cons, run_keys, run_keys,
    show keys (pair pre.length) = (List.range' pre.length 2).map typeName from rfl,
    ← List.map_append, ← List.map_append, List.range_eq_range']
  rw [List.range'_append_1, Nat.add_assoc]
  simpa using congrArg (List.map typeName)
    (List.range'_append_1 (s := 0) (m := pre.length) (n := 2 + post.length))

theorem unique_keys (N : Nat) : ((List.range N).map typeName).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  let sp := ((List.range N).map (some ∘ typeName)).toArray
  have a := resolve_typeName sp N i (by simp [sp]) (List.mem_range.mp hi)
  have b := resolve_typeName sp N j (by simp [sp]) (List.mem_range.mp hj)
  rw [h, b] at a
  exact (Except.ok.inj a).symm

theorem unreserved (i : Nat) : reservedTypeNames.contains (typeName i) = false := by
  have h : reservedTypeNames.all (fun s => !(s.toList.head? == some 't')) = true := by decide
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  intro hi
  have := List.all_eq_true.mp h _ hi
  simp [typeName, toString] at this

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.CompileBack
