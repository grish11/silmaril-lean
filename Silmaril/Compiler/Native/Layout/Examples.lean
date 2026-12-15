module

import Silmaril.Compiler.Native.Layout.Defs
import Silmaril.Data.Layout.Cerberus.Defs
import Silmaril.Prelude.CLayout.Examples

/-! Compiler sizeof, alignment and member lookup against the typed C fixtures. -/

namespace Silmaril.Compiler.Native.Layout

open Data.Layout.Cerb (toTags toCtype ident)
open CLayout.Examples (inner payload envelope summary)

private def env : Data.Layout.Env := [
  ⟨.struct, "Inner", [
    ⟨"c", .int .char .plain, none, none⟩, ⟨"x", .int .long .signed, none, none⟩]⟩,
  ⟨.union, "Payload", [
    ⟨"bytes", .array (.int .char .plain) 9, none, none⟩, ⟨"d", .float .double, none, none⟩]⟩,
  ⟨.struct, "Envelope", [
    ⟨"tag", .int .char .plain, none, none⟩, ⟨"u", .union "Payload", none, none⟩,
    ⟨"xs", .array (.struct "Inner") 2, none, none⟩, ⟨"tail", .int .char .plain, none, none⟩]⟩]

private def observe (t : Data.Layout.CTy) (names : List String) :
    Option (Nat × Nat × List Nat) := do
  let tags ← toTags env
  let ty ← toCtype env t
  let (size, align) ← (sizeAlign tags ty).toOption
  let offs ← names.mapM fun name => (memberOf tags ty (ident name)).toOption.map Prod.fst
  return (size, align, offs)

example : observe (.struct "Inner") ["c", "x"] = some (summary inner.defaultLayout) := by
  decide +kernel

example : observe (.union "Payload") ["bytes", "d"] = some (summary payload.defaultLayout) := by
  decide +kernel

example : observe (.struct "Envelope") ["tag", "u", "xs", "tail"] =
    some (summary (envelope false).defaultLayout) := by decide +kernel

/-- Resolve xs[1].x using the member type returned by the compiler. -/
private def nestedOffset : Option Nat := do
  let tags ← toTags env
  let ty ← toCtype env (.struct "Envelope")
  let (start, .mk _ (.array elem (some 2))) ← (memberOf tags ty (ident "xs")).toOption | none
  let (stride, _) ← (sizeAlign tags elem).toOption
  let (off, _) ← (memberOf tags elem (ident "x")).toOption
  return start + stride + off

example : nestedOffset = some 48 := by decide +kernel
example : observe (.union "Payload") ["missing"] = none := by decide +kernel

end Silmaril.Compiler.Native.Layout
