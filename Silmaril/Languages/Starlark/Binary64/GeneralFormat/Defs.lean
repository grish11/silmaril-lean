module

public import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Defs
public import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754 (F64)
open Silmaril.Numeric.Ieee754.Binary64Signs (magnitudeBits)

def generalZeros (count : Nat) : String := String.ofList (List.replicate count '0')

def generalMantissa : List Char → String
  | first :: next :: rest => String.ofList (first :: '.' :: next :: rest)
  | digits => String.ofList digits

/-- Format the selected digit sequence; `point` is the number of positions
before the decimal point in fixed notation, possibly negative. -/
def generalLayout (upper : Bool) (digits : List Char) (point : Int) : String :=
  if point ≤ -4 ∨ 6 < point then
    generalMantissa digits ++ scientificExponentText upper (point - 1)
  else if point ≤ 0 then
    "0." ++ generalZeros (-point).toNat ++ String.ofList digits
  else if point.toNat < digits.length then
    String.ofList (digits.take point.toNat) ++ "." ++ String.ofList (digits.drop point.toNat)
  else String.ofList digits ++ generalZeros (point.toNat - digits.length) ++ ".0"

def generalDecimalText (upper : Bool) (selected : ShortestDecimal) : String :=
  let sign := if selected.negative then "-" else ""
  if selected.number.coefficient = 0 then sign ++ "0.0"
  else
    let digits := Nat.toDigits 10 selected.number.coefficient
    sign ++ generalLayout upper digits ((digits.length : Int) + selected.number.exponent)

/-- Pinned Go's general percent layout, applied to a separately selected
exact shortest candidate. This is not the stock `str`/`repr` dispatcher. -/
def generalFloatText (upper : Bool) (bits : UInt64) : String :=
  match shortestDecimal? bits with
  | some selected => generalDecimalText upper selected
  | none =>
    if magnitudeBits bits = 0x7ff0000000000000 then
      if (F64.ofBits bits).signBit then "-inf" else "+inf"
    else "nan"

end Silmaril.Languages.Starlark.Binary64
