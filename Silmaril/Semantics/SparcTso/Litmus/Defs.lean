module

public import Silmaril.Semantics.SparcTso.Execution.Defs

/-!
# SPARC TSO: litmus pomsets of §3.4

Concrete pomsets for the IRIW, Dekker and Peterson discussions of Kavanagh–Brookes
(arXiv:1711.00931v4) §3.4, over the locations `L4` and values `ℕ` of
`ExecutionExamples`. Threads are padded with `δ` to the five events of
`ExecutionExamples.twoThreads`; `⟦δ⟧` is the unit of `◁`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.ExecutionExamples

open L4

/-- A Peterson-shaped TSO pomset whose reads agree with a sequentially consistent
run: `x̄:=1 → x:=1 → x=2 → δ → δ` in parallel with `x̄:=2 → x:=2 → x=2 → δ → δ`.
It is executable from the intended initial state (`petersonOk_exec`), so that state
does not make the Peterson claim vacuous. -/
abbrev petersonOk : Pomset.{0} (Act L4 ℕ) :=
  twoThreads fun t i => match t, i with
    | false, 0 => .bufWrite x 1 | false, 1 => .write x 1 | false, 2 => .read x 2
    | true, 0 => .bufWrite x 2 | true, 1 => .write x 2 | true, 2 => .read x 2
    | _, _ => .skip

/-- `[x̄:=1, x:=1, x̄:=2, x:=2, x=2, x=2, δ, δ, δ, δ]`. -/
def petersonOkΛ : List (Slot petersonOk) :=
  [(false, 0), (false, 1), (true, 0), (true, 1), (false, 2), (true, 2), (false, 3), (false, 4),
    (true, 3), (true, 4)].map .inl

/-- The intended Peterson initial state restricted to `x`: `[x:v, x̄:v₀]`. -/
def xAt (v : ℕ) : BState L4 ℕ
  | .glob .x => some v
  | .buf .x => some .zero
  | _ => none

end Silmaril.Semantics.SparcTso.ExecutionExamples
