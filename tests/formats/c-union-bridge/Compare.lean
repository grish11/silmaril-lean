module

import Silmaril.Prelude.CUnion.Bridge.Examples
meta import Silmaril.Prelude.CUnion.Bridge.Examples

/-! Compare all marked bytes of a derived union with objects initialized in C. -/

open Silmaril Silmaril.CUnion Silmaril.CUnion.BridgeExamples

private def check (name : String) (x : Sample) : IO Unit := do
  let t := ScalarABI.Target.x86_64SysV
  let m := layoutRepIn t Sample
  let image := LayoutRep.Selector.encode (M := layoutRepIn t Sample) x
  unless (reader t).discriminator.read image == some (Sample.variant x) &&
      kind t (view m x) == Sample.variant x do throw (IO.userError "arm recovery failed")
  for i in [:image.size] do
    if m.meaningful x i then
      IO.println s!"  if (((const unsigned char*)&{name})[{i}] != {image[i]!}) return 1;"

public def main : IO Unit := do
  let l := layoutIn ScalarABI.Target.x86_64SysV Sample
  IO.println "typedef union { unsigned char octet; unsigned short half; } Word;"
  IO.println "typedef struct { unsigned char channel; unsigned long long ticks; } Timed;"
  IO.println "typedef struct { signed char tag; union { Word raw; Timed timed; } payload; } Sample;"
  IO.println s!"_Static_assert(sizeof(Sample) == {l.size}, \"size\");"
  IO.println s!"_Static_assert(_Alignof(Sample) == {l.align}, \"alignment\");"
  IO.println "int main(void) {"
  IO.println "  Sample a = {-128, {.raw.octet = 42}};"
  IO.println "  Sample b = {-128, {.raw.half = 0xcafe}};"
  IO.println "  Sample c = {73, {.timed = {4, 0x0123456789abcdefULL}}};"
  check "a" (.raw (.octet 42))
  check "b" (.raw (.half 0xcafe))
  check "c" (.timed 4 0x0123456789abcdef)
  IO.println "  return 0; }"
