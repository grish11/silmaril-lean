module

public import Silmaril.Wasm.Wax.Full.Fragment.Defs
public import Silmaril.Wasm.Wax.Parse.Defs
public import Silmaril.Wasm.Wax.Elab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Fragment

@[expose] public section

/-! # The Wax Core Fragment as a subset of full Wax: theorems

* `retractModule_embedModule`: the retraction undoes the inclusion, up to `normModule`, for
  every location and every splice-free module.
* `embedModule_eq_iff`: two splice-free fragment modules have the same image iff they have
  the same normal form, so the inclusion is injective on normal forms
  (`embedModule_injective_of_norm`).
* Witnesses that each restriction is real: the identification `do {}` / `do () {}`, and full
  ASTs the retraction rejects (hints, out-of-fragment constructors, a guarded attribute, an
  `exact` import, `v128`, named block parameters, an empty `br_table`, a splice field).
* `ParserSound` and `LoweringSound` state what the full-layer parser and lowering must
  satisfy on the fragment's domain. The full-layer functions do not exist yet, so these are
  definitions; `parse_lower_of_sound` shows how they compose.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-! ## Inclusion and retraction -/

/-- **Retraction after inclusion** at the instruction level. -/
theorem retractInstr_embedInstr (l : Loc) (i : Wax.Instr) :
    retractInstr (embedInstr l i) = some (normInstr i) :=
  Proofs.retractInstr_embed l i

/-- The inclusion does not distinguish an instruction from its normal form. -/
theorem embedInstr_normInstr (l : Loc) (i : Wax.Instr) :
    embedInstr l (normInstr i) = embedInstr l i :=
  Proofs.embedInstr_norm l i

/-- **Retraction after inclusion** for modules, at any location `l`. -/
theorem retractModule_embedModule (l : Loc) (m : Wax.Module) (h : spliceFree m = true) :
    retractModule (embedModule l m) = some (normModule m) :=
  Proofs.retractModule_embedModule l m h

/-- The inclusion does not distinguish a module from its normal form. -/
theorem embedModule_normModule (l : Loc) (m : Wax.Module) :
    embedModule l (normModule m) = embedModule l m :=
  Proofs.embedModule_normModule l m

/-- `normModule` is idempotent on the domain. -/
theorem normModule_normModule (m : Wax.Module) (h : spliceFree m = true) :
    normModule (normModule m) = normModule m :=
  Proofs.normModule_normModule m h

/-- **The kernel of the inclusion is exactly `normModule`.** -/
theorem embedModule_eq_iff (l : Loc) {a b : Wax.Module} (ha : spliceFree a = true)
    (hb : spliceFree b = true) :
    embedModule l a = embedModule l b ↔ normModule a = normModule b :=
  ⟨fun h => Option.some.inj <| by
      rw [← retractModule_embedModule l a ha, ← retractModule_embedModule l b hb, h],
    fun h => by rw [← embedModule_normModule l a, h, embedModule_normModule]⟩

/-- **Exact injection on normal forms.** -/
theorem embedModule_injective_of_norm (l : Loc) {a b : Wax.Module} (ha : spliceFree a = true)
    (hb : spliceFree b = true) (na : normModule a = a) (nb : normModule b = b)
    (h : embedModule l a = embedModule l b) : a = b := by
  rw [← na, ← nb]; exact (embedModule_eq_iff l ha hb).1 h

/-! ## Witnesses -/

/-- `do {}` and `do () {}` are different fragment ASTs. -/
theorem block_omitted_ne_empty :
    Wax.Instr.block none none [] ≠ Wax.Instr.block none (some ⟨[], []⟩) [] := by
  simp

/-- …with the same full AST, as upstream's parser gives them (`blocktype`): the inclusion is
not injective, and `normBlockType` is what it identifies. -/
theorem embed_block_omitted_eq_empty (l : Loc) :
    embedInstr l (.block none none []) = embedInstr l (.block none (some ⟨[], []⟩) []) := rfl

/-- A branch hint is outside the fragment. -/
theorem retractInstr_hint (l : Loc) :
    retractInstr (.mk .nop l { branch := some ⟨true, l⟩ }) = none := rfl

/-- So is a qualified name `ns::x`. -/
theorem retractInstr_path (l : Loc) (ns x : Ident) :
    retractInstr (node l (.path ns x)) = none := rfl

/-- A `br_table` with no default label has no fragment counterpart. -/
theorem retractInstr_brTable_nil (l : Loc) (i : Full.Instr Loc) :
    retractInstr (node l (.brTable [] i)) = none := rfl

/-- A named block parameter (not produced by upstream's parser) is rejected. -/
theorem retractBlockType_named (l : Loc) (x : Ident) :
    retractBlockType ⟨[⟨(some x, .i32), l⟩], []⟩ = none := rfl

/-- `v128` is outside the fragment. -/
theorem retractValType_v128 : retractValType .v128 = none := rfl

/-- A conditional-compilation guard on an attribute is outside the fragment. -/
theorem retractAttribute_guard (l : Loc) (c : Located Full.Cond) :
    retractAttribute { name := "export", value := none, guard := some c, span := l } = none :=
  rfl

/-- An `exact` function import is outside the fragment. -/
theorem retractImportKind_exact (t : Option Ident) (s : Option Full.FuncType) :
    retractImportKind (.func t s true) = none := rfl

/-- A struct type with a `..` splice is outside the fragment. -/
theorem retractCompType_splice (l : Loc) :
    retractCompType (.struct [spliceField l]) = none := rfl

/-- A fragment struct field named `..` is outside the domain, and the retraction does not
return it. -/
theorem retractModule_splice_name (l : Loc) :
    let m : Wax.Module := [.types [⟨"t", none, true, .struct [("..", ⟨false, .i8⟩)]⟩]]
    spliceFree m = false ∧ retractModule (embedModule l m) = none := ⟨rfl, rfl⟩

/-! ## Parser and lowering commutation (stated for the full layer)

A syntax inclusion says nothing about acceptance or meaning. These are the properties the
full-layer parser (`Full.parseString`, `docs/projects/wasm-wax-full.md`) and a full lowering
must have on the fragment's exact domain: the sources the fragment parser accepts, and the
retractable full ASTs the fragment lowering accepts. Neither direction of acceptance is
assumed by the theorems above. -/

/-- **Parser soundness on the fragment:** what the fragment parser accepts, the full parser
accepts, with a result whose retraction is the fragment's (normalized) AST. -/
def ParserSound {ε : Type} (fullParse : String → Except ε (Full.Module Loc)) : Prop :=
  ∀ s m, Wax.parseString s = .ok m →
    ∃ y, fullParse s = .ok y ∧ retractModule y = some (normModule m)

/-- **Lowering soundness on the fragment:** on a retractable full AST that the fragment
lowering accepts, the full lowering gives the same Core module, whatever the locations. -/
def LoweringSound {ε : Type} (fullLower : Full.Module Loc → Except ε Wasm.Module) : Prop :=
  ∀ y m w, retractModule y = some m → Wax.lower m = .ok w → fullLower y = .ok w

/-- Lowering soundness covers every image of the inclusion. -/
theorem LoweringSound.embed {ε : Type} {fullLower : Full.Module Loc → Except ε Wasm.Module}
    (h : LoweringSound fullLower) (l : Loc) {m : Wax.Module} {w : Wasm.Module}
    (hm : spliceFree m = true) (hw : Wax.lower (normModule m) = .ok w) :
    fullLower (embedModule l m) = .ok w :=
  h _ _ _ (retractModule_embedModule l m hm) hw

/-- The two statements compose: source the fragment parses and lowers, the full pipeline
parses and lowers to the same module. -/
theorem parse_lower_of_sound {ε ε' : Type} {fullParse : String → Except ε (Full.Module Loc)}
    {fullLower : Full.Module Loc → Except ε' Wasm.Module} (hp : ParserSound fullParse)
    (hl : LoweringSound fullLower) {s : String} {m : Wax.Module} {w : Wasm.Module}
    (hs : Wax.parseString s = .ok m) (hw : Wax.lower (normModule m) = .ok w) :
    ∃ y, fullParse s = .ok y ∧ fullLower y = .ok w :=
  let ⟨y, hy, hr⟩ := hp s m hs
  ⟨y, hy, hl y _ w hr hw⟩

end Silmaril.Wasm.Wax.Full.Fragment
