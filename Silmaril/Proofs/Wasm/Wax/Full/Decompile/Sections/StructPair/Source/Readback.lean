module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Names
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Lexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Parser

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.StructPair
open Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FuncTypeResRoundTrip
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL (SType)
open Silmaril.Wasm.Wax.Full.Binary.Decode.NumericGroups (Signature)

public theorem fieldRT_pair (n : Nat) :
    FieldRT ⟨tokens n, 1, Convert.L (.type_ (pair n))⟩ (text n) := by
  refine ⟨render_pair n, pair_ascii n, pair_lex n, ?_, ?_, pair_cursor n⟩
  · exact ⟨.rec_, _, rfl, by simp, rfl⟩
  · change 1 ≤ 64 * 25
    decide

private def scalar : Wasm.NumType → SType
  | .int .i32 => .i32
  | .int .i64 => .i64
  | .float .f32 => .f32
  | .float .f64 => .f64

private theorem scalar_full (t : Wasm.NumType) : (scalar t).full = Convert.numType t := by
  rcases t with ⟨_ | _⟩ | ⟨_ | _⟩ <;> rfl

private def sigRT (x : Signature × Nat) : FieldSeg × String :=
  let tn := Convert.typeName x.2
  let ps := x.1.params.map scalar
  let rs := x.1.results.map scalar
  (typeDeclRSeg tn ps rs, typeDeclRText tn ps rs)

private theorem sig_target (x : Signature × Nat) :
    (sigRT x).1.target = Convert.L (.type_ (numeric x.1 x.2)) := by
  simp [sigRT, typeDeclRSeg, typeDeclRTarget, funcTypeR, numeric, Convert.L,
    Convert.ident, Located.noLoc, List.map_map, Function.comp_def, scalar_full]

public theorem readback (pre post : List Signature) :
    ∃ s p, Render.render (ast pre post) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = ast pre post := by
  let n := pre.length
  let middle : FieldSeg × String := (⟨tokens n, 1, Convert.L (.type_ (pair n))⟩, text n)
  let fields := pre.zipIdx.map sigRT ++ middle :: (post.zipIdx (n + 2)).map sigRT
  have ok : ∀ p ∈ fields, FieldRT p.1 p.2 := by
    intro p hp
    simp only [fields, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with ⟨x, _, rfl⟩ | rfl | ⟨x, _, rfl⟩
    · exact fieldRT_typeDeclR _ _ _ (typeName_ok x.2)
    · exact fieldRT_pair n
    · exact fieldRT_typeDeclR _ _ _ (typeName_ok x.2)
  have target : fields.map (fun p => p.1.target) = ast pre post := by
    simp [fields, middle, n, ast, groups, List.map_map, Function.comp_def, sig_target]
  rw [← target]
  exact parseString_render_fields fields ok

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source
