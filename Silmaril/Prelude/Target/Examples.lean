module

import Silmaril.Prelude.Target.Category.Thms
import Silmaril.Prelude.Target.Thms
import Silmaril.Prelude.ABI.Placement.Defs

/-! Exact spelling, compiler identity, loss of information at the scalar table and placement. -/

namespace Silmaril.Target

example : parse? .clang "x86_64-unknown-linux-gnu" = some clang64 := rfl
example : parse? .clang "i386-unknown-linux-gnu" = some clang32 := rfl
example : parse? .gcc "x86_64-linux-gnu" = some gcc64 := rfl
example : parse? .gcc "i686-linux-gnu" = some gcc32 := rfl
example : parse? .rust "x86_64-unknown-linux-gnu" = some rust64 := rfl
example : parse? .rust "i686-unknown-linux-gnu" = some rust32 := rfl

example : canon? Triple (⟨"x86_64-pc-linux-musl"⟩ : Spelling .clang) =
    some ("x86_64", "pc", "linux-musl") := rfl
example : canon? (X86Linux .gcc) ("x86_64", "", "linux-gnu") = some gcc64 := rfl
example : parse? .clang "x86_64-unknown-linux-gnux32" = none := rfl
example : parse? .gcc "x86_64--linux-gnu" = none := rfl
example : parse? .rust "x86_64-linux-gnu" = none := rfl
example : fromTriple? .rust ("i386", "unknown", "linux-gnu") = none := rfl
example : NoImage Triple (⟨"aarch64-unknown-linux-gnu"⟩ : Spelling .rust) :=
  (Spelling.noImage_iff _).2 rfl

example : triple clang64 = triple rust64 := rfl
example : key clang64 ≠ key rust64 := by decide
example : triple gcc64 ≠ triple clang64 := by decide
example : ¬ InFamily (X86Linux .clang) .gcc := fun h => by cases h.family_eq

example : Obj.root = Image.SpecificObj.raw Triple := rfl
example (h : (Obj.of (X86Linux .clang)).obj.carrier) : key h = (.clang, triple h) := rfl
example (h : (linux .gcc).obj.carrier) : key h = (.gcc, triple h) := rfl
example (h : Obj.root.obj.carrier) : triple h = h := rfl
example : IsTarget.family Obj.root.obj.carrier = none := rfl
example (s : (spellings .rust).obj.carrier) : canon? Triple s = s.triple? := rfl
example : (Obj.toRoot (Obj.of (X86Linux .clang))).hom.fn clang32 =
    ("i386", "unknown", "linux-gnu") := rfl
example : ((normalize .rust).hom.fn ⟨"i686-unknown-linux-gnu"⟩).state = some rust32 := rfl
example : ((normalize .rust).hom.fn ⟨"i686-pc-linux-gnu"⟩).state = none := rfl

private def musl64 : X86Linux .clang := { clang64 with env := .musl }

example : triple musl64 ≠ triple clang64 := by decide
example : (scalarTables .clang).obj.mem ((toScalar .clang).hom.fn clang64) (triple musl64) :=
  ⟨musl64, rfl, rfl⟩
example (f : Family) (r : Triple) : ¬ (scalarTables f).obj.mem .win64 r := by
  rintro ⟨⟨a, v, e, h⟩, he, _⟩
  cases a <;> cases he

private def profile {f} (t : X86Linux f) : ScalarProfile f := ABIFamily.resolve t
private def fields : List ScalarABI.CScalar := [.char, .pointer, .char]

example : target (profile clang64) = clang64 := ABIFamily.target_resolve _
example : ABI.layout (profile gcc32) ScalarABI.CScalar.double = (8, 4) := rfl
example : ABI.layout (profile rust64) ScalarABI.RustScalar.usize = (8, 8) := rfl
example : ABI.layout (profile rust32) ScalarABI.Scalar.i64 = (8, 4) := rfl
example : (ABI.natural (profile clang64) fields).endOffset true = 24 := by decide +kernel
example : (ABI.natural (profile clang32) fields).endOffset true = 12 := by decide +kernel

-- Extensions may register instances only at concrete tables or raw triples.
section

private inductive Tag where | wide
local instance : ABI.Aligned ScalarABI.Target.x86_64SysV Tag where
  size _ := 16
  alignment _ := 16
  positive _ := by decide

example : ABI.layout clang64.scalar Tag.wide = (16, 16) := rfl
example : ABI.layout gcc64.scalar Tag.wide = (16, 16) := rfl
example : ABI.layout rust64.scalar Tag.wide = (16, 16) := rfl
example : ABI.layout (ABIFamily.resolve gcc64 : ScalarProfile .gcc) Tag.wide = (16, 16) := rfl
example : True := by
  fail_if_success have : ABI.Aligned clang32.scalar Tag := inferInstance
  trivial

private class Only32 (a : ScalarABI.Target) : Prop
local instance : Only32 .i386SysV := ⟨⟩

example : Only32 clang32.scalar := inferInstance
example : Only32 gcc32.scalar := inferInstance
example : Only32 rust32.scalar := inferInstance

private class AtTriple (r : Triple) : Prop
local instance : AtTriple ("x86_64", "unknown", "linux-gnu") := ⟨⟩
local instance : AtTriple ("i686", "", "linux-gnu") := ⟨⟩

example : AtTriple (triple (triple clang64)) := inferInstance
example : AtTriple (key gcc32).2 := inferInstance
example : AtTriple (triple (target (ABIFamily.resolve rust64 : ScalarProfile .rust))) :=
  inferInstance
example : AtTriple (canon Triple rust64) := by
  change AtTriple (triple rust64)
  infer_instance

end
end Silmaril.Target
