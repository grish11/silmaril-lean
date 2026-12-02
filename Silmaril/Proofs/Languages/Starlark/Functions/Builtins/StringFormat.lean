module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem position_eq {args index next out} (ran : FormatPositions args index next out) :
    formatPositional args index next = out := by
  cases ran <;> simp_all [formatPositional]

private theorem position_run (args index next) :
    FormatPositions args index next (formatPositional args index next) := by
  cases read : args.positional[index]? with
  | none => simpa [formatPositional, read] using FormatPositions.miss (next := next) read
  | some => simpa [formatPositional, read] using FormatPositions.hit (next := next) read

private theorem named_eq {args name out} (ran : FormatNames args name out) :
    formatNamed args name = out := by
  cases ran with
  | hit found => rw [formatNamed, found]
  | «attribute» found attr => rw [formatNamed, found]; simp only [attr, ite_true]
  | element found attr elem => rw [formatNamed, found]; simp only [attr, elem, Bool.false_eq_true, ite_false, ite_true]
  | nested found attr elem nested => rw [formatNamed, found]; simp only [attr, elem, nested, Bool.false_eq_true, ite_false, ite_true]
  | miss found attr elem nested => rw [formatNamed, found]; simp only [attr, elem, nested, Bool.false_eq_true, ite_false]

private theorem named_run (args name) : FormatNames args name (formatNamed args name) := by
  cases found : args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) with
  | some entry =>
    rcases entry with ⟨key, value⟩
    exact named_eq (.hit found) ▸ FormatNames.hit found
  | none =>
    cases attr : name.contains 46
    · cases elem : name.contains 91
      · cases nested : name.contains 123
        · exact named_eq (.miss found attr elem nested) ▸ FormatNames.miss found attr elem nested
        · exact named_eq (.nested found attr elem nested) ▸ FormatNames.nested found attr elem nested
      · exact named_eq (.element found attr elem) ▸ FormatNames.element found attr elem
    · exact named_eq (.attribute found attr) ▸ FormatNames.attribute found attr

private theorem selection_eq {args numbering name out} (ran : SelectsFormat args numbering name out) :
    selectFormat args numbering name = out := by
  cases ran with
  | first ran | next ran => exact position_eq ran
  | automaticAfterManual => rfl
  | manualAfterAutomatic decimal => simp [selectFormat, decimal]
  | manual policy decimal ran =>
    rcases policy with rfl | rfl <;> simp [selectFormat, decimal, position_eq ran]
  | named decimal ran => simp [selectFormat, decimal, named_eq ran, Functor.map]

private theorem selection_run (args numbering name) :
    SelectsFormat args numbering name (selectFormat args numbering name) := by
  cases name with
  | nil =>
    cases numbering with
    | unused => exact .first (position_run ..)
    | manual => exact .automaticAfterManual
    | automatic => exact .next (position_run ..)
  | cons first rest =>
    cases decimal : formatDecimal (first :: rest) 0 with
    | none => simpa [selectFormat, decimal, Functor.map] using
        SelectsFormat.named (numbering := numbering) decimal (named_run ..)
    | some index =>
      cases numbering with
      | unused => simpa [selectFormat, decimal] using SelectsFormat.manual (Or.inl rfl) decimal (position_run ..)
      | manual => simpa [selectFormat, decimal] using SelectsFormat.manual (Or.inr rfl) decimal (position_run ..)
      | automatic => simpa [selectFormat, decimal] using SelectsFormat.manualAfterAutomatic decimal

private theorem render_string {quoted value bytes} (read : Value.stringBytes? value = some bytes) :
    renderFormat quoted value =
      if !quoted then .ok (.bytes bytes)
      else if bytes.all (· < 128) then .ok (.quoted bytes)
      else .error (.formatValue value true) := by
  cases value <;> cases read <;> cases quoted <;> rfl

private theorem render_eq {quoted value out} (ran : RendersFormat quoted value out) :
    renderFormat quoted value = out := by
  cases ran with
  | plain bytes mode => simp [render_string bytes, mode]
  | quote bytes mode ascii =>
    rw [render_string bytes, mode]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ascii, ite_true]
  | nonAscii bytes mode ascii =>
    rw [render_string bytes, mode]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ascii]
  | excluded bytes notNone notBool notInt =>
    cases value with
    | scalar scalar =>
      cases scalar with
      | none => exact (notNone rfl).elim
      | bool => exact (notBool _ rfl).elim
      | int => exact (notInt _ rfl).elim
      | float => rfl
    | string | rawString => cases bytes
    | _ => rfl
  | _ => rfl

private theorem rendersString {value : Value} {bytes : Array UInt8} (quoted : Bool)
    (read : value.stringBytes? = some bytes) : RendersFormat quoted value (renderFormat quoted value) := by
  cases quoted
  · exact render_eq (.plain read rfl) ▸ RendersFormat.plain read rfl
  · cases ascii : bytes.all (· < 128)
    · exact render_eq (.nonAscii read rfl ascii) ▸ RendersFormat.nonAscii read rfl ascii
    · exact render_eq (.quote read rfl ascii) ▸ RendersFormat.quote read rfl ascii

private theorem render_run (quoted : Bool) (value : Value) :
    RendersFormat quoted value (renderFormat quoted value) := by
  cases value with
  | scalar scalar =>
    cases scalar with
    | none => exact .none
    | bool flag => exact .boolean flag
    | int number => exact .integer number
    | float => exact .excluded rfl (by simp) (by simp) (by simp)
  | string | rawString => exact rendersString quoted rfl
  | _ => exact .excluded rfl (by simp) (by simp) (by simp)

private theorem field_eq {args : Actual} {numbering : FormatNumbering} {body : List UInt8}
    {out : Except Error (FormatNumbering × FormatPiece)}
    (ran : FormatsField args numbering (parseFormatField body) out) :
    formatField args numbering body = out := by
  cases ran with
  | badSelection h => simp [formatField, selection_eq h, bind, Except.bind]
  | badSpec h spec =>
    simp [formatField, selection_eq h, bind, Except.bind, spec]
  | badConversion h spec plain quoted =>
    simp [formatField, selection_eq h, bind, Except.bind, spec, beq_iff_eq, plain, quoted]
  | plain h spec conv rendered =>
    simp [formatField, selection_eq h, bind, Except.bind, spec, conv, render_eq rendered, Functor.map]
  | quoted h spec conv rendered =>
    simp [formatField, selection_eq h, bind, Except.bind, spec, conv, render_eq rendered, Functor.map]

private theorem field_total (args : Actual) (numbering : FormatNumbering) (field : FormatField) :
    ∃ out, FormatsField args numbering field out := by
  have ran := selection_run args numbering field.name
  cases selected : selectFormat args numbering field.name with
  | error => exact ⟨_, .badSelection (selected ▸ ran)⟩
  | ok result =>
    obtain ⟨next, value⟩ := result
    by_cases spec : field.specification = []
    · by_cases plain : field.conversion = [115]
      · exact ⟨_, .plain (selected ▸ ran) spec plain (render_run ..)⟩
      · by_cases quoted : field.conversion = [114]
        · exact ⟨_, .quoted (selected ▸ ran) spec quoted (render_run ..)⟩
        · exact ⟨_, .badConversion (selected ▸ ran) spec plain quoted⟩
    · exact ⟨_, .badSpec (selected ▸ ran) spec⟩

private theorem advanceField_eq {args : Actual} {numbering : FormatNumbering} {reversed : List UInt8}
    {byte : UInt8} {out : Except Error FormatTransition}
    (ran : AdvancesFormatField args numbering reversed byte out) :
    advanceFormatField args numbering reversed byte = out := by
  cases ran with
  | takeByte different => simp [advanceFormatField, beq_iff_eq, different]
  | close field => simp [advanceFormatField, field_eq field, Functor.map]

private theorem advanceField_total (args : Actual) (numbering : FormatNumbering)
    (reversed : List UInt8) (byte : UInt8) : ∃ out, AdvancesFormatField args numbering reversed byte out := by
  by_cases closes : byte = 125
  · subst byte
    obtain ⟨_, ran⟩ := field_total args numbering (parseFormatField reversed.reverse)
    exact ⟨_, .close ran⟩
  · exact ⟨_, .takeByte closes⟩

private theorem advance_eq {args : Actual} {numbering : FormatNumbering} {mode : FormatMode}
    {byte : UInt8} {out : Except Error FormatTransition}
    (ran : AdvancesFormat args numbering mode byte out) : advanceFormat args numbering mode byte = out := by
  cases ran with
  | literal noOpen noClose => simp [advanceFormat, beq_iff_eq, noOpen, noClose]
  | startField noOpen field => simp [advanceFormat, beq_iff_eq, noOpen, advanceField_eq field]
  | field field => exact advanceField_eq field
  | badClose noClose => simp [advanceFormat, beq_iff_eq, noClose]
  | _ => rfl

private theorem advance_total (args : Actual) (numbering : FormatNumbering) (mode : FormatMode) (byte : UInt8) :
    ∃ out, AdvancesFormat args numbering mode byte out := by
  cases mode with
  | literal =>
    by_cases openBrace : byte = 123
    · subst byte; exact ⟨_, .openBrace⟩
    · by_cases closeBrace : byte = 125
      · subst byte; exact ⟨_, .closeBrace⟩
      · exact ⟨_, .literal openBrace closeBrace⟩
  | openBrace =>
    by_cases escape : byte = 123
    · subst byte; exact ⟨_, .openEscape⟩
    · obtain ⟨_, field⟩ := advanceField_total args numbering [] byte
      exact ⟨_, .startField escape field⟩
  | closeBrace =>
    by_cases escape : byte = 125
    · subst byte; exact ⟨_, .closeEscape⟩
    · exact ⟨_, .badClose escape⟩
  | field reversed =>
    obtain ⟨_, field⟩ := advanceField_total args numbering reversed byte
    exact ⟨_, .field field⟩

private theorem scan_eq {args : Actual} {input : List UInt8} {numbering : FormatNumbering}
    {mode : FormatMode} {out : Except Error (List FormatPiece)}
    (ran : ScansFormat args input numbering mode out) (reversed : List FormatPiece) :
    scanFormat args input numbering mode reversed = out.map (reversed.reverse ++ ·) := by
  induction ran generalizing reversed with
  | @done numbering mode => cases mode <;> simp [scanFormat, finishFormat, Functor.map, Except.map]
  | error step => simp [scanFormat, advance_eq step, bind, Except.bind, Except.map]
  | skip step _ ih => simpa [scanFormat, advance_eq step, bind, Except.bind] using ih reversed
  | @emit byte rest numbering next mode after piece out step _ ih =>
    rw [scanFormat, advance_eq step]
    change scanFormat args rest next after (piece :: reversed) = _
    rw [ih]
    cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem scan_total (args : Actual) (input : List UInt8) (numbering : FormatNumbering)
    (mode : FormatMode) : ∃ out, ScansFormat args input numbering mode out := by
  induction input generalizing numbering mode with
  | nil => exact ⟨_, .done⟩
  | cons byte rest ih =>
    obtain ⟨result, step⟩ := advance_total args numbering mode byte
    cases result with
    | error => exact ⟨_, .error step⟩
    | ok pair =>
      obtain ⟨next, after, piece⟩ := pair
      obtain ⟨_, ran⟩ := ih next after
      cases piece with
      | none => exact ⟨_, .skip step ran⟩
      | some => exact ⟨_, .emit step ran⟩

private theorem piece_size (piece : FormatPiece) : piece.size = piece.contents.length := by
  cases piece <;> simp [FormatPiece.size, FormatPiece.contents, List.length_flatMap] <;> omega

private theorem plan_size (pieces : List FormatPiece) :
    (pieces.map FormatPiece.size).sum = (pieces.flatMap FormatPiece.contents).length := by
  simp only [List.length_flatMap, ← piece_size]

private theorem format_eq {template : Array UInt8} {args : Actual} {out : Except Error Value}
    (ran : Formats template args out) : formatQuery template args = out := by
  cases ran with
  | failed scanned =>
    simp [formatQuery, scan_eq scanned [], Except.map, bind, Except.bind]
  | oversized scanned size =>
    simp only [formatQuery, scan_eq scanned [], Except.map, List.reverse_nil, List.nil_append,
      bind, Except.bind, plan_size, checkSequenceSize, ite_eq_right (Nat.not_le.mpr size)]
  | rendered scanned size =>
    simp only [formatQuery, scan_eq scanned [], Except.map, List.reverse_nil, List.nil_append,
      bind, Except.bind, plan_size, checkSequenceSize, ite_eq_left size]
    rfl

theorem formats_iff_formatQuery (template : Array UInt8) (args : Actual) (out : Except Error Value) :
    Formats template args out ↔ formatQuery template args = out := by
  constructor
  · exact format_eq
  · intro computed
    suffices ∃ result, Formats template args result by
      obtain ⟨_, ran⟩ := this
      exact ((format_eq ran).symm.trans computed) ▸ ran
    obtain ⟨result, scanned⟩ := scan_total args template.toList .unused .literal
    cases result with
    | error => exact ⟨_, .failed scanned⟩
    | ok pieces =>
      by_cases fits : (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit
      · exact ⟨_, .rendered scanned fits⟩
      · exact ⟨_, .oversized scanned (Nat.lt_of_not_ge fits)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
