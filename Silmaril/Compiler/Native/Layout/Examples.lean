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

/-- The flexible member forces tail alignment without contributing a payload. -/
private def flexible : Option (Nat × Nat × Nat) := do
  let c ← Data.Layout.Cerb.toMember env ⟨"c", .int .char .plain, none, none⟩
  let elem ← toCtype env (.float .double)
  let tag := Data.Layout.Cerb.tagSym env .struct "Flex"
  let defn := Cerberus.TagDefinition.struct [c]
    (some (.mk (.mk []) (ident "xs") Data.Layout.Cerb.noQuals elem))
  let tags : Cerberus.Mem.Concrete.Tags :=
    { definitions := Cerberus.Map.ofList [(tag, (.unknown, defn))] }
  let ty := Cerberus.Ctype.mk [] (.struct tag)
  let (size, align) ← (sizeAlign tags ty).toOption
  let (off, _) ← (memberOf tags ty (ident "xs")).toOption
  return (size, align, off)

example : flexible = some (8, 8, 8) := by decide +kernel

private def invalidAlignment : Option (Nat × Nat) := do
  let bad : Data.Layout.Env := [⟨.union, "Bad", [⟨"x", .int .int .signed, some 3, none⟩]⟩]
  let tags ← toTags bad
  let ty ← toCtype bad (.union "Bad")
  (sizeAlign tags ty).toOption

example : invalidAlignment = none := by decide +kernel

end Silmaril.Compiler.Native.Layout
