module
import Silmaril.Prelude.CUnion.Rep.Examples
meta import Silmaril.Prelude.CUnion.Rep.Examples

/-! Compare only marked bytes. C can leave padding unspecified. -/

open Silmaril Silmaril.CUnion.RepExamples

public def main : IO Unit := do
  IO.println "typedef struct { unsigned char tag; union { unsigned char small; unsigned short wide; } u; } Reading;"
  IO.println s!"_Static_assert(sizeof(Reading) == {(layoutOf Reading).size}, \"wrong ABI\");"
  IO.println "int main(void) {"
  for (x, init) in [(Reading.small 42, "{2, {.small = 42}}"), (.wide 291, "{7, {.wide = 291}}")] do
    let m := layoutRep Reading
    let image := LayoutRep.Selector.encode (M := layoutRep Reading) x
    unless reader.discriminator.read image == some (variant x) do
      throw (IO.userError "selector and discriminator disagree")
    IO.println ("  { Reading r = " ++ init ++ ";")
    IO.println "    const unsigned char *p = (const unsigned char *)&r;"
    for i in [:image.size] do
      if m.meaningful x i then
        IO.println s!"    if (p[{i}] != {image[i]!}) return 1;"
    IO.println "  }"
  IO.println "  return 0; }"
