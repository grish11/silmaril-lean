module

public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

def stringSearchBound (kind : StringSearch) (start : Bool) (length : Nat) :
    Option Lists.Value → Except Error Nat :=
  checkedWindowBound (.stringSearchBoundType kind start) (.stringSearchBoundOverflow kind start)
    length (if start then 0 else length)

/-- Inspect only offsets at which the whole needle can fit, starting at the
selected end. Adjacent candidates are one byte apart, including overlaps. -/
def byteSearch (reverse : Bool) (window needle : ByteArray) : Option Nat :=
  let count := window.size + 1 - needle.size
  let offset := fun step => if reverse then count - 1 - step else step
  ((List.range count).find? fun step =>
    let i := offset step
    (window.extract i (i + needle.size)).data == needle.data).map offset

/-- Go checks the required string before converting either optional bound. The
window stays in bytes, including when its endpoints cut through code points. -/
def stringSearchQuery (kind : StringSearch) (receiver : String) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Except Error Int := do
  let .string needle := needle | throw (.stringSearchNeedleType kind needle)
  let bytes := receiver.toUTF8
  let first ← stringSearchBound kind true bytes.size start
  let last ← stringSearchBound kind false bytes.size stop
  match byteSearch kind.reverse (bytes.extract first last) needle.toUTF8 with
  | some offset => return Int.ofNat (first + offset)
  | none => if kind.requiresMatch then throw (.substringNotFound kind) else return -1

def stringSearchAt (kind : StringSearch) (receiver : String) (needle : Lists.Value)
    (start stop : Option Lists.Value) : Meaning Lists.Value :=
  fromExcept ((stringSearchQuery kind receiver needle start stop).map fun offset =>
    .scalar (.int offset))

end Silmaril.Languages.Starlark.Functions.Builtins
