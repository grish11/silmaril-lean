module

import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Body.Defs

/-! # Tests of the numeric and locals lanes, end to end

Each function is elaborated (`Elab.elabFunc`), then lowered (`Lower.lowerFunc`) to the
text target. The result is compared with the reference compiler's WAT (`wax` v0.3.0,
`-f wat`), written unfolded:

```
fn add(x: i32, y: i32) -> i32 { x + y; }
fn f() -> i64 { let a = 3; let b: i64 = 5000000000; b + 1; }
fn g(p: f32) -> f32 { let q = p * 2.5; -q; }
fn h(n: i32) -> i32 { let m = -5; m += n; let n = m <<  2; !n; }
fn k() -> i64 { 1 << 40; }
```

```
(func $add (param $x i32) (param $y i32) (result i32)
  (i32.add (local.get $x) (local.get $y)))
(func $f (result i64) (local $a i32) (local $b i64)
  (local.set $a (i32.const 3)) (local.set $b (i64.const 5000000000))
  (i64.add (local.get $b) (i64.const 1)))
(func $g (param $p f32) (result f32) (local $q f32)
  (local.set $q (f32.mul (local.get $p) (f32.const 2.5))) (f32.neg (local.get $q)))
(func $h (param $n i32) (result i32) (local $m i32) (local $n_2 i32)
  (local.set $m (i32.const -5)) (local.set $m (i32.add (local.get $m) (local.get $n)))
  (local.set $n_2 (i32.shl (local.get $m) (i32.const 2))) (i32.eqz (local.get $n_2)))
(func $k (result i64) (i64.shl (i64.const 1) (i64.const 40)))
```
-/

namespace Silmaril.Wasm.Wax.Full.Lower.BodyTests

meta section

open Target Elab

def l : Loc := ⟨0, 0⟩
def e (d : InstrDesc Loc) : Instr Loc := .mk d l {}
def id (s : String) : Ident := ⟨s, l⟩
def get (s : String) : Instr Loc := e (.get (id s))
def int (s : String) : Instr Loc := e (.int s)
def flt (s : String) : Instr Loc := e (.float s)
def bin (op : BinOp) (a b : Instr Loc) : Instr Loc := e (.binOp ⟨op, l⟩ a b)
def un (op : UnOp) (a : Instr Loc) : Instr Loc := e (.unOp ⟨op, l⟩ a)
def let1 (x : String) (t : Option ValType) (v : Instr Loc) : Instr Loc :=
  e (.let_ [(some (id x), t)] (some v))

/-- A WAT-like rendering of the flat instructions these lanes produce. -/
def showIdx : TIdx → String | .id s => "$" ++ s | .num n => toString n
def showI : TInstr → String
  | .localGet x => "local.get " ++ showIdx x
  | .localSet x => "local.set " ++ showIdx x
  | .localTee x => "local.tee " ++ showIdx x
  | .globalGet x => "global.get " ++ showIdx x
  | .const (.i32 s) => "i32.const " ++ s | .const (.i64 s) => "i64.const " ++ s
  | .const (.f32 s) => "f32.const " ++ s | .const (.f64 s) => "f64.const " ++ s
  | .binOp (.i32 .add) => "i32.add" | .binOp (.i64 .add) => "i64.add"
  | .binOp (.f32 .mul) => "f32.mul" | .binOp (.i32 .shl) => "i32.shl"
  | .binOp (.i64 .shl) => "i64.shl" | .binOp (.i32 .sub) => "i32.sub"
  | .unOp (.f32 .neg) => "f32.neg" | .unOp (.i32 .eqz) => "i32.eqz"
  | .drop => "drop"
  | _ => "?"
def showTy : TValType → String
  | .i32 => "i32" | .i64 => "i64" | .f32 => "f32" | .f64 => "f64" | _ => "?"

/-- Elaborate and lower one function; render its locals and body. -/
def compile (name : String) (params : List (String × ValType)) (results : List ValType)
    (body : List (Instr Loc)) : String :=
  let sign : FuncType := ⟨params.map fun (n, t) => ⟨(some (id n), t), l⟩, results⟩
  match Elab.run {} (elabFunc (params.map fun (n, t) => (some (id n), t)) results body l) with
  | .error d => "elab error: " ++ d.message
  | .ok (typed, store) =>
    match lowerFunc ⟨store, {}⟩ (id name) none (some sign) typed [] with
    | .ok (.func _ _ locals code _ _) =>
      " ".intercalate (locals.map (fun (n, t) => s!"(local ${n.getD "?"} {showTy t})") ++ code.map showI)
    | .ok _ => "?"
    | .error m => "lower error: " ++ m

#guard compile "add" [("x", .i32), ("y", .i32)] [.i32] [bin .add (get "x") (get "y")] ==
  "local.get $x local.get $y i32.add"

#guard compile "f" [] [.i64] [let1 "a" none (int "3"), let1 "b" (some .i64) (int "5000000000"),
    bin .add (get "b") (int "1")] ==
  "(local $a i32) (local $b i64) i32.const 3 local.set $a i64.const 5000000000 local.set $b local.get $b i64.const 1 i64.add"

#guard compile "g" [("p", .f32)] [.f32] [let1 "q" none (bin .mul (get "p") (flt "2.5")),
    un .neg (get "q")] ==
  "(local $q f32) local.get $p f32.const 2.5 f32.mul local.set $q local.get $q f32.neg"

#guard compile "h" [("n", .i32)] [.i32] [let1 "m" none (un .neg (int "5")),
    e (.set (id "m") (some ⟨.add, l⟩) (get "n")), let1 "n" none (bin .shl (get "m") (int "2")),
    un .not (get "n")] ==
  "(local $m i32) (local $n_2 i32) i32.const -5 local.set $m local.get $m local.get $n i32.add local.set $m local.get $m i32.const 2 i32.shl local.set $n_2 local.get $n_2 i32.eqz"

#guard compile "k" [] [.i64] [bin .shl (int "1") (int "40")] ==
  "i64.const 1 i64.const 40 i64.shl"

-- Literal classification: `3000000000` is still a number (it fits u32), a literal past
-- u32 is a large integer, and `1e39` does not fit f32.
#guard Literal.intType "3000000000" == .number && Literal.intType "5000000000" == .largeInt
#guard Literal.floatType "3.4e38" == .float && Literal.floatType "1e39" == .valtype f64
#guard Literal.floatType "0x1.fffffep127" == .float && Literal.floatType "0x1p128" == .valtype f64

-- Type errors are reported, not lowered.
#guard (compile "bad" [] [.i32] [bin .add (int "1") (flt "1.5")]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [bin .and (flt "1.5") (int "1")]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [let1 "x" (some .i64) (int "1"), get "x"]).startsWith "elab error"
#guard (compile "bad" [] [] [int "1"]).startsWith "elab error"
#guard (compile "bad" [] [.i32] [get "nope"]).startsWith "elab error"
-- An instruction of an unimplemented lane is reported with its lane.
#guard compile "bad" [] [] [e .unreachable] == "elab error: not elaborated yet: owned by the control lane"

end

end Silmaril.Wasm.Wax.Full.Lower.BodyTests
