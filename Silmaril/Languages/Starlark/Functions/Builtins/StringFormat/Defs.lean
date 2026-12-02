module

public import Silmaril.Languages.Starlark.Functions.Arguments.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- Named fields leave positional numbering alone. -/
inductive FormatNumbering where
  | unused
  | manual
  | automatic (next : Nat)

inductive FormatMode where
  | literal
  | openBrace
  | closeBrace
  | field (reversed : List UInt8)

/-- A fragment of the checked rendering plan. Quoted strings are validated
as ASCII before the plan records them. -/
inductive FormatPiece where
  | byte (value : UInt8)
  | bytes (value : Array UInt8)
  | quoted (ascii : Array UInt8)

/-- Split at the first delimiter, discarding it when present. -/
def cutFormat (delimiter : UInt8) (input : List UInt8) : List UInt8 × Option (List UInt8) :=
  let (before, suffix) := input.span (· != delimiter)
  (before, match suffix with | [] => none | _ :: tail => some tail)

structure FormatField where
  name : List UInt8
  conversion : List UInt8
  specification : List UInt8

/-- Pinned Go separates the first bang before it considers a colon. -/
def parseFormatField (body : List UInt8) : FormatField :=
  match cutFormat 33 body with
  | (name, some rest) =>
    let (conversion, specification) := cutFormat 58 rest
    ⟨name, conversion, specification.getD []⟩
  | (_, none) =>
    let (name, specification) := cutFormat 58 body
    ⟨name, [115], specification.getD []⟩

/-- Pinned amd64 Go uses signed 64-bit arithmetic and abandons numeric
classification as soon as a step is negative or reaches a nondigit. -/
def formatDecimal : List UInt8 → Int64 → Option Nat
  | [], accumulator => some accumulator.toInt.toNat
  | byte :: rest, accumulator =>
    if byte < 48 || byte > 57 then none
    else
      let next := accumulator * 10 + Int64.ofNat (byte.toNat - 48)
      if next < 0 then none else formatDecimal rest next

def formatNamed (args : Actual) (name : List UInt8) : Except Error Lists.Value :=
  match args.keywords.find? (fun entry => entry.1.toUTF8.data.toList == name) with
  | some (_, value) => .ok value
  | none =>
    if name.contains 46 then .error (.formatAttribute name)
    else if name.contains 91 then .error (.formatElement name)
    else if name.contains 123 then .error .formatNested
    else .error (.formatMissingKeyword name)

def formatPositional (args : Actual) (index : Nat) (next : FormatNumbering) :
    Except Error (FormatNumbering × Lists.Value) :=
  match args.positional[index]? with
  | some value => .ok (next, value)
  | none => .error (.formatIndex index)

/-- A numbering conflict precedes positional lookup. Named lookups use the
first matching entry of the reached expanded keyword list. -/
def selectFormat (args : Actual) (numbering : FormatNumbering) (name : List UInt8) :
    Except Error (FormatNumbering × Lists.Value) :=
  match name with
  | [] =>
    match numbering with
    | .manual => .error .formatAutomaticAfterManual
    | .unused => formatPositional args 0 (.automatic 1)
    | .automatic index => formatPositional args index (.automatic (index + 1))
  | _ :: _ =>
    match formatDecimal name 0 with
    | none => (numbering, ·) <$> formatNamed args name
    | some index =>
      match numbering with
      | .automatic _ => .error .formatManualAfterAutomatic
      | .unused | .manual => formatPositional args index .manual

def formatHexDigit (nibble : UInt8) : UInt8 :=
  if nibble < 10 then 48 + nibble else 87 + nibble

/-- Go quoting for ASCII strings, including both delimiters that need
escaping and the named control escapes. -/
def quoteFormatByte (byte : UInt8) : List UInt8 :=
  match byte with
  | 34 | 92 => [92, byte]
  | 7 => [92, 97]
  | 8 => [92, 98]
  | 9 => [92, 116]
  | 10 => [92, 110]
  | 11 => [92, 118]
  | 12 => [92, 102]
  | 13 => [92, 114]
  | _ =>
    if byte < 32 || byte == 127 then [92, 120, formatHexDigit (byte / 16), formatHexDigit (byte % 16)]
    else [byte]

def FormatPiece.contents : FormatPiece → List UInt8
  | .byte value => [value]
  | .bytes value => value.toList
  | .quoted ascii => [34] ++ ascii.toList.flatMap quoteFormatByte ++ [34]

def FormatPiece.size : FormatPiece → Nat
  | .byte _ => 1
  | .bytes value => value.size
  | .quoted ascii => 2 + (ascii.toList.map fun byte => (quoteFormatByte byte).length).sum

/-- The admitted scalar renderings match Go for both conversions. Text and
raw strings can be copied unchanged. Only ASCII strings enter quoting. -/
def renderFormat (quoted : Bool) (value : Lists.Value) : Except Error FormatPiece :=
  match value with
  | .scalar .none => .ok (.bytes "None".toUTF8.data)
  | .scalar (.bool flag) => .ok (.bytes (if flag then "True" else "False").toUTF8.data)
  | .scalar (.int number) => .ok (.bytes (toString number).toUTF8.data)
  | _ =>
    match value.stringBytes? with
    | some bytes =>
      if !quoted then .ok (.bytes bytes)
      else if bytes.all (· < 128) then .ok (.quoted bytes)
      else .error (.formatValue value true)
    | none => .error (.formatValue value quoted)

/-- Field lookup precedes specification and conversion validation. -/
def formatField (args : Actual) (numbering : FormatNumbering) (body : List UInt8) :
    Except Error (FormatNumbering × FormatPiece) := do
  let field := parseFormatField body
  let (next, value) ← selectFormat args numbering field.name
  if !field.specification.isEmpty then .error (.formatSpec field.specification)
  else
    let quoted ←
      if field.conversion == [115] then .ok false
      else if field.conversion == [114] then .ok true
      else .error (.formatConversion field.conversion)
    (next, ·) <$> renderFormat quoted value

abbrev FormatTransition := FormatNumbering × FormatMode × Option FormatPiece

def advanceFormatField (args : Actual) (numbering : FormatNumbering)
    (reversed : List UInt8) (byte : UInt8) : Except Error FormatTransition :=
  if byte == 125 then
    (fun (next, piece) => (next, .literal, some piece)) <$> formatField args numbering reversed.reverse
  else .ok (numbering, .field (byte :: reversed), none)

/-- A pending brace needs at most one byte of lookahead. Only a reached
field is parsed and rendered. -/
def advanceFormat (args : Actual) (numbering : FormatNumbering) (mode : FormatMode)
    (byte : UInt8) : Except Error FormatTransition :=
  match mode with
  | .literal =>
    if byte == 123 then .ok (numbering, .openBrace, none)
    else if byte == 125 then .ok (numbering, .closeBrace, none)
    else .ok (numbering, .literal, some (.byte byte))
  | .openBrace =>
    if byte == 123 then .ok (numbering, .literal, some (.byte byte))
    else advanceFormatField args numbering [] byte
  | .closeBrace =>
    if byte == 125 then .ok (numbering, .literal, some (.byte byte))
    else .error .formatSingleClose
  | .field reversed => advanceFormatField args numbering reversed byte

def finishFormat : FormatMode → Except Error Unit
  | .literal => .ok ()
  | .closeBrace => .error .formatSingleClose
  | .openBrace | .field _ => .error .formatUnmatchedOpen

def scanFormat (args : Actual) : List UInt8 → FormatNumbering → FormatMode →
    List FormatPiece → Except Error (List FormatPiece)
  | [], _, mode, reversed => (fun () => reversed.reverse) <$> finishFormat mode
  | byte :: rest, numbering, mode, reversed => do
    let (next, mode, piece) ← advanceFormat args numbering mode byte
    scanFormat args rest next mode (match piece with | none => reversed | some part => part :: reversed)

def formatQuery (template : Array UInt8) (args : Actual) : Except Error Lists.Value := do
  let pieces ← scanFormat args template.toList .unused .literal []
  checkSequenceSize (pieces.map FormatPiece.size).sum
  return Lists.Value.ofStringBytes (pieces.flatMap FormatPiece.contents).toArray

def formatAt (template : Array UInt8) (args : Actual) : Meaning Lists.Value :=
  fromExcept (formatQuery template args)

end Silmaril.Languages.Starlark.Functions.Builtins
