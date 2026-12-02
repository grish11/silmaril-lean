module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Expanded positional lookup by index, preserving the numbering state
chosen by the caller. -/
inductive FormatPositions (args : Actual) (index : Nat) (next : FormatNumbering) :
    Except Error (FormatNumbering × Lists.Value) → Prop where
  | hit {value : Lists.Value} : args.positional[index]? = some value → FormatPositions args index next (.ok (next, value))
  | miss : args.positional[index]? = none → FormatPositions args index next (.error (.formatIndex index))

/-- Exact keyword lookup precedes the diagnostics for unsupported field syntax. -/
inductive FormatNames (args : Actual) (name : List UInt8) : Except Error Lists.Value → Prop where
  | hit {key : String} {value : Lists.Value} :
      args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) = some (key, value) →
      FormatNames args name (.ok value)
  | attribute :
      args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) = none →
      name.contains 46 = true → FormatNames args name (.error (.formatAttribute name))
  | element :
      args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) = none →
      name.contains 46 = false → name.contains 91 = true →
      FormatNames args name (.error (.formatElement name))
  | nested :
      args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) = none →
      name.contains 46 = false → name.contains 91 = false → name.contains 123 = true →
      FormatNames args name (.error .formatNested)
  | miss :
      args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) = none →
      name.contains 46 = false → name.contains 91 = false → name.contains 123 = false →
      FormatNames args name (.error (.formatMissingKeyword name))

inductive SelectsFormat (args : Actual) : FormatNumbering → List UInt8 →
    Except Error (FormatNumbering × Lists.Value) → Prop where
  | first {out} : FormatPositions args 0 (.automatic 1) out → SelectsFormat args .unused [] out
  | next {index out} :
      FormatPositions args index (.automatic (index + 1)) out → SelectsFormat args (.automatic index) [] out
  | automaticAfterManual : SelectsFormat args .manual [] (.error .formatAutomaticAfterManual)
  | manualAfterAutomatic {index first rest selected} :
      formatDecimal (first :: rest) 0 = some selected →
      SelectsFormat args (.automatic index) (first :: rest) (.error .formatManualAfterAutomatic)
  | manual {numbering first rest index out} :
      (numbering = .unused ∨ numbering = .manual) → formatDecimal (first :: rest) 0 = some index →
      FormatPositions args index .manual out → SelectsFormat args numbering (first :: rest) out
  | named {numbering first rest out} :
      formatDecimal (first :: rest) 0 = none → FormatNames args (first :: rest) out →
      SelectsFormat args numbering (first :: rest) (out.map (numbering, ·))

inductive RendersFormat (quoted : Bool) : Lists.Value → Except Error FormatPiece → Prop where
  | none : RendersFormat quoted (.scalar .none) (.ok (.bytes "None".toUTF8.data))
  | boolean (flag : Bool) :
      RendersFormat quoted (.scalar (.bool flag)) (.ok (.bytes (if flag then "True" else "False").toUTF8.data))
  | integer (number : Int) :
      RendersFormat quoted (.scalar (.int number)) (.ok (.bytes (toString number).toUTF8.data))
  | plain {value bytes} :
      value.stringBytes? = some bytes → quoted = false → RendersFormat quoted value (.ok (.bytes bytes))
  | quote {value bytes} :
      value.stringBytes? = some bytes → quoted = true → bytes.all (· < 128) = true →
      RendersFormat quoted value (.ok (.quoted bytes))
  | nonAscii {value bytes} :
      value.stringBytes? = some bytes → quoted = true → bytes.all (· < 128) = false →
      RendersFormat quoted value (.error (.formatValue value quoted))
  | excluded {value : Lists.Value} :
      value.stringBytes? = none → value ≠ .scalar .none →
      (∀ flag, value ≠ .scalar (.bool flag)) → (∀ number, value ≠ .scalar (.int number)) →
      RendersFormat quoted value (.error (.formatValue value quoted))

/-- Selection is completed before the two formatting suffixes are checked. -/
inductive FormatsField (args : Actual) (numbering : FormatNumbering) (field : FormatField) :
    Except Error (FormatNumbering × FormatPiece) → Prop where
  | badSelection {error : Error} : SelectsFormat args numbering field.name (.error error) →
      FormatsField args numbering field (.error error)
  | badSpec {next : FormatNumbering} {value : Lists.Value} :
      SelectsFormat args numbering field.name (.ok (next, value)) → field.specification ≠ [] →
      FormatsField args numbering field (.error (.formatSpec field.specification))
  | badConversion {next : FormatNumbering} {value : Lists.Value} :
      SelectsFormat args numbering field.name (.ok (next, value)) → field.specification = [] →
      field.conversion ≠ [115] → field.conversion ≠ [114] →
      FormatsField args numbering field (.error (.formatConversion field.conversion))
  | plain {next : FormatNumbering} {value : Lists.Value} {out : Except Error FormatPiece} :
      SelectsFormat args numbering field.name (.ok (next, value)) → field.specification = [] →
      field.conversion = [115] →
      RendersFormat false value out → FormatsField args numbering field (out.map (next, ·))
  | quoted {next : FormatNumbering} {value : Lists.Value} {out : Except Error FormatPiece} :
      SelectsFormat args numbering field.name (.ok (next, value)) → field.specification = [] →
      field.conversion = [114] →
      RendersFormat true value out → FormatsField args numbering field (out.map (next, ·))

/-- A field closes at the first closing brace. Nonclosing input is retained
verbatim for selector and conversion parsing. -/
inductive AdvancesFormatField (args : Actual) (numbering : FormatNumbering)
    (reversed : List UInt8) : UInt8 → Except Error FormatTransition → Prop where
  | takeByte {byte : UInt8} : byte ≠ 125 →
      AdvancesFormatField args numbering reversed byte (.ok (numbering, .field (byte :: reversed), none))
  | close {out : Except Error (FormatNumbering × FormatPiece)} :
      FormatsField args numbering (parseFormatField reversed.reverse) out →
      AdvancesFormatField args numbering reversed 125
        (out.map fun (next, piece) => (next, .literal, some piece))

/-- Ordinary text, escaped braces, and reached replacement fields are distinct
steps, so a suffix cannot preempt an earlier field failure. -/
inductive AdvancesFormat (args : Actual) (numbering : FormatNumbering) :
    FormatMode → UInt8 → Except Error FormatTransition → Prop where
  | openBrace : AdvancesFormat args numbering .literal 123 (.ok (numbering, .openBrace, none))
  | closeBrace : AdvancesFormat args numbering .literal 125 (.ok (numbering, .closeBrace, none))
  | literal {byte : UInt8} : byte ≠ 123 → byte ≠ 125 →
      AdvancesFormat args numbering .literal byte (.ok (numbering, .literal, some (.byte byte)))
  | openEscape : AdvancesFormat args numbering .openBrace 123 (.ok (numbering, .literal, some (.byte 123)))
  | startField {byte : UInt8} {out : Except Error FormatTransition} : byte ≠ 123 →
      AdvancesFormatField args numbering [] byte out →
      AdvancesFormat args numbering .openBrace byte out
  | closeEscape : AdvancesFormat args numbering .closeBrace 125 (.ok (numbering, .literal, some (.byte 125)))
  | badClose {byte : UInt8} : byte ≠ 125 →
      AdvancesFormat args numbering .closeBrace byte (.error .formatSingleClose)
  | field {reversed : List UInt8} {byte : UInt8} {out : Except Error FormatTransition} :
      AdvancesFormatField args numbering reversed byte out →
      AdvancesFormat args numbering (.field reversed) byte out

/-- Consume input left to right, emitting a plan in source order. -/
inductive ScansFormat (args : Actual) : List UInt8 → FormatNumbering → FormatMode →
    Except Error (List FormatPiece) → Prop where
  | done {numbering : FormatNumbering} {mode : FormatMode} :
      ScansFormat args [] numbering mode ((finishFormat mode).map fun () => [])
  | error {byte : UInt8} {rest : List UInt8} {numbering : FormatNumbering} {mode : FormatMode} {error : Error} :
      AdvancesFormat args numbering mode byte (.error error) →
      ScansFormat args (byte :: rest) numbering mode (.error error)
  | skip {byte : UInt8} {rest : List UInt8} {numbering next : FormatNumbering} {mode after : FormatMode}
      {out : Except Error (List FormatPiece)} :
      AdvancesFormat args numbering mode byte (.ok (next, after, none)) →
      ScansFormat args rest next after out → ScansFormat args (byte :: rest) numbering mode out
  | emit {byte : UInt8} {rest : List UInt8} {numbering next : FormatNumbering} {mode after : FormatMode}
      {piece : FormatPiece} {out : Except Error (List FormatPiece)} :
      AdvancesFormat args numbering mode byte (.ok (next, after, some piece)) →
      ScansFormat args rest next after out →
      ScansFormat args (byte :: rest) numbering mode (out.map (piece :: ·))

/-- The bound applies to the length of the logical output, after all reached
syntax, selection and rendering checks succeed. -/
inductive Formats (template : Array UInt8) (args : Actual) : Except Error Lists.Value → Prop where
  | failed {error : Error} : ScansFormat args template.toList .unused .literal (.error error) →
      Formats template args (.error error)
  | oversized {pieces : List FormatPiece} : ScansFormat args template.toList .unused .literal (.ok pieces) →
      sequenceSizeLimit < (pieces.flatMap FormatPiece.contents).length →
      Formats template args (.error (.sequenceSizeLimit (pieces.flatMap FormatPiece.contents).length))
  | rendered {pieces : List FormatPiece} : ScansFormat args template.toList .unused .literal (.ok pieces) →
      (pieces.flatMap FormatPiece.contents).length ≤ sequenceSizeLimit →
      Formats template args (.ok (Lists.Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray))

end Silmaril.Languages.Starlark.Functions.Builtins
