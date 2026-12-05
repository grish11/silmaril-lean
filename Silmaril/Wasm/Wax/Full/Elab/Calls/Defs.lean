module

public import Silmaril.Wasm.Wax.Full.Elab.Lane.Defs

@[expose] public section

/-! # The calls lane, and the numeric method intrinsics

This lane covers two things:
* Direct calls and tail calls (`become`) to a declared function, typed against the
  callee's signature. A tail call is also checked against the caller's results.
* The numeric method intrinsics `e.m(…)`: `type_unary_intrinsic_call` and
  `type_binary_intrinsic_call` of `src/lib-wax/typing.ml` (commit
  `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

It declines calls through a local or another value (`call_ref`, the gc lane), methods
it does not know (memory, table, SIMD and array methods), path intrinsics
(`i64::add128`, `v128::…`), and tail calls of intrinsics.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Calls

open Elab

/-- A call: a direct call to a declared function (`call`/`return_call`), or a numeric
method intrinsic `e.m(…)` (`type_unary_intrinsic_call`, `type_binary_intrinsic_call`). -/
def elabCall (h : Hooks) (tail : Bool) (f : Instr Loc) (args : List (Instr Loc)) : ElabM (Option TypedInstr) := do
  let loc := f.info
  let wrap (f' : TypedInstr) (args' : List TypedInstr) (cells : Array Cell) : TypedInstr :=
    .mk (if tail then .tailCall f' args' else .call f' args') ⟨cells, loc⟩ {}
  match f.desc with
  | .get x =>
    match ← resolveVariable x with
    | .func sig => do
      let args' ← args.mapM h.elabInstr
      let vals := args'.foldl (fun acc a => acc ++ a.info.cells) #[]
      let ps ← sig.params.mapM fun p => do fresh (.valtype (← resolveValType loc p))
      checkValues loc vals ps.toArray
      let rs ← sig.results.mapM fun r => do fresh (.valtype (← resolveValType loc r))
      if tail then
        checkValues loc rs.toArray (← get).returns
        markUnreachable
      let f' : TypedInstr := .mk (.get x) ⟨#[], x.loc⟩ {}
      return some (wrap f' args' (if tail then #[] else rs.toArray))
    | _ => return none
  | .structGet recv meth =>
    let unary := ["clz", "ctz", "popcnt", "extend8_s", "extend16_s", "abs", "ceil", "floor",
      "trunc", "nearest", "sqrt", "to_bits", "from_bits"]
    let binary := ["rotl", "rotr", "min", "max", "copysign"]
    if tail then return none
    else if unary.contains meth.desc && args.isEmpty then
      let r' ← h.elabInstr recv
      let c ← one r'
      let t ← getT c
      let res ← match t, meth.desc with
        | .valtype ⟨.i32, _⟩, "from_bits" => fresh (.valtype f32)
        | .valtype ⟨.i64, _⟩, "from_bits" => fresh (.valtype f64)
        | .valtype ⟨.f32, _⟩, "to_bits" => fresh (.valtype i32)
        | .valtype ⟨.f64, _⟩, "to_bits" => fresh (.valtype i64)
        | .float, "to_bits" | .number, "to_bits" | .largeInt, "to_bits" | .unknown, "to_bits" => do
          setT c (.valtype f64); fresh (.valtype i64)
        | .number, "from_bits" | .int, "from_bits" | .unknown, "from_bits" => do
          setT c (.valtype i32); fresh (.valtype f32)
        | .largeInt, "from_bits" => do setT c (.valtype i64); fresh (.valtype f64)
        | t, m =>
          if ["clz", "ctz", "popcnt", "extend8_s", "extend16_s"].contains m then
            if t == .number || t == .unknown then do setT c .int; pure c
            else if t == .largeInt then do setT c (.valtype i64); pure c
            else if t == .int || isIntVT t then pure c
            else fail meth.loc s!"`{m}` needs an integer receiver"
          else if ["to_bits", "from_bits"].contains m then fail meth.loc s!"invalid receiver for `{m}`"
          else
            if t == .number || t == .unknown || t == .largeInt then do setT c .float; pure c
            else if t == .float || isFloatVT t then pure c
            else fail meth.loc s!"`{m}` needs a float receiver"
      return some (wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [] #[res])
    else if binary.contains meth.desc then
      let r' ← h.elabInstr recv
      let args' ← args.mapM h.elabInstr
      let [a'] := args' | fail loc s!"`{meth.desc}` takes one argument"
      let c1 ← one r'
      let c2 ← one a'
      let isInt := meth.desc == "rotl" || meth.desc == "rotr"
      let t1 ← getT c1
      let t2 ← getT c2
      if t1.isAbstract && t2.isAbstract then mergeT c1 c2 (if isInt then .int else .float)
      else
        if t1.isAbstract then mergeT c1 c2 t2
        else if t2.isAbstract then mergeT c1 c2 t1
        if isInt then checkInt meth.loc c1 c2 else checkFloat meth.loc c1 c2
      return some (wrap (.mk (.structGet r' meth) ⟨#[], loc⟩ {}) [a'] #[c1])
    else return none
  | _ => return none


def elabLane (h : Hooks) (i : Instr Loc) : ElabM (Option TypedInstr) :=
  match i.desc with
  | .call f args => elabCall h false f args
  | .tailCall f args => elabCall h true f args
  | _ => pure none

def lane : ElabLane := ⟨"calls", elabLane⟩

end Silmaril.Wasm.Wax.Full.Elab.Calls
