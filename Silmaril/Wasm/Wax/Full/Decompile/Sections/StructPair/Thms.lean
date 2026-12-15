module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.StructPair.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Sections.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Conversion
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Resolution

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.StructPair

open Binary.Decode.NumericGroups

/-- Each surrounding declaration agrees with the production converter at its supplied index. -/
theorem numeric_field (s : Signature) (i : Nat) :
    Convert.typeField i (coreSingle s) = .ok (Convert.L (.type_ (numeric s i))) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.numeric_field s i

/-- Generated names in a flat type space resolve to their corresponding slots. -/
theorem resolve_typeName (sp : Resolve.Space) (N i : Nat)
    (h : sp.toList = (List.range N).map (some ∘ Convert.typeName)) (hi : i < N) :
    sp.resolve "type" (.id (Convert.typeName i)) = .ok i :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.resolve_typeName sp N i h hi

/-- Lower the WAX groups with identity remapping. Every type name
resolves to its absolute slot. Explicit resolution erases type and field names
and returns exactly the type table of the ordinary writer. -/
theorem name_erasure (pre post : List Signature) :
    ∃ rs env funcs eligible,
      (groups pre post).mapM (Lower.recType id) = .ok rs ∧
      Resolve.spaces (rs.map .types) = .ok env ∧
      env.types.toList = (List.range (pre.length + 2 + post.length)).map (some ∘ Convert.typeName) ∧
      (∀ i < pre.length + 2 + post.length,
        env.types.resolve "type" (.id (Convert.typeName i)) = .ok i) ∧
      Resolve.explicitTypes env (rs.map .types) = .ok ((typesModule pre post).types, funcs, eligible) :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.name_erasure pre post

/-- Both production entry points return the same named AST. Its types lower
and resolve back to the exact anonymous table of the ordinary writer. -/
theorem conversion (pre post : List Signature) (hs : payloadBound pre post < 2 ^ 32) :
    Convert.decompile (coreModule pre post hs) = .ok (ast pre post) ∧
    Convert.decompileBytes (typesBytes pre post) = .ok (ast pre post) ∧
    ∃ rs env funcs eligible,
      (groups pre post).mapM (Lower.recType id) = .ok rs ∧
      Resolve.spaces (rs.map .types) = .ok env ∧
      Resolve.explicitTypes env (rs.map .types) = .ok ((typesModule pre post).types, funcs, eligible) := by
  obtain ⟨hm, hb⟩ := Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.conversion pre post hs
  obtain ⟨rs, env, fs, es, hl, he, _, _, ht⟩ := name_erasure pre post
  exact ⟨hm, hb, rs, env, fs, es, hl, he, ht⟩

/-- The only accepted exception to numeric singleton groups is the specified
pair, in a bounded types-only module. All other groups are numeric singletons. -/
theorem only_pair {m : Wasm.Module} {d : Module Loc} (h : Convert.decompile m = .ok d)
    {x : Wasm.RecType × Nat} (hx : x ∈ m.types.zipIdx) (hn : ¬ Sections.TypeGroup x.1) :
    m = { types := m.types } ∧ 25 + (m.types.map Convert.signatureBytesBound).sum < 2 ^ 32 ∧
      (∃ hi, x.1 = corePair x.2 hi) ∧
      ∀ y ∈ m.types.zipIdx, y.2 ≠ x.2 → Sections.TypeGroup y.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.only_pair h hx hn

end Silmaril.Wasm.Wax.Full.Decompile.StructPair
