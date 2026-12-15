module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs

/-! Source-only fallback for a single function with nested guarded, stepped whiles.
No compiler or decompiler is needed to select the profile. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Render.Guarded

def reads (x : String) : Instr Loc → Bool
  | .mk (.get y) l h => decide (y = ⟨x, l⟩ ∧ h = {})
  | _ => false

def updates : Instr Loc → Bool
  | .mk (.set x (some ⟨.sub, _⟩) v) _ h => x.desc == "n" && reads "k" v && decide (h = {})
  | _ => false

/-- A source block contributes a name. An unlabelled while contributes none. -/
def frame? : Instr Loc → Option (Option String × List (Instr Loc))
  | .mk (.while_ none g (some s) ⟨bs, _⟩) _ h =>
    if reads "n" g && updates s && decide (h = {}) then some (none, bs) else none
  | .mk (.block (some x) ⟨[], []⟩ ⟨[.mk (.while_ none g (some s) ⟨bs, _⟩) _ h], _⟩) _ z =>
    if reads "n" g && updates s && decide (h = {} ∧ z = {}) then some (some x.desc, bs) else none
  | _ => none

private theorem smaller {i name bs} (e : frame? i = some (name, bs)) : sizeOf bs < sizeOf i := by
  unfold frame? at e; split at e <;> simp_all <;> omega

/-- Count absolute allocations across siblings and bound only depths actually used. -/
structure Text where
  words : List String
  locals : Nat := 0
  depth : Nat := 0

def Text.then_ (a b : Text) : Text :=
  ⟨a.words ++ b.words, a.locals + b.locals, max a.depth b.depth⟩

def label (n : Nat) := String.ofList ('X' :: List.replicate n 'X')

def copyK : List String := ["k", "=", "n", ";"]

def atom? (ns : List String) (depth : Nat → Nat) : Instr Loc → Option Text
  | .mk (.brIf x v) _ h => do
    guard (reads "k" v && decide (h = {}))
    let i ← ns.idxOf? x.desc
    return ⟨["br_if", "'", label (ns.length - 1 - i), "k", ";"], 0, depth i⟩
  | .mk (.set x none v) _ h =>
    if x.desc == "k" && reads "n" v && decide (h = {}) then some ⟨copyK, 0, 0⟩
    else if x.desc == "n" && reads "k" v && decide (h = {}) then some ⟨["n", "=", "k", ";"], 0, 0⟩
    else none
  | .mk (.let_ [(some x, some .i32)] (some v)) _ h =>
    if x.desc == "n" && reads "n" v && decide (h = {}) then some ⟨["let", "n", ":", "i32", "=", "n", ";"], 1, 0⟩
    else none
  | _ => none

def enclose (n : Nat) (x : Option String) (b : Text) : Text :=
  let inner := ["while", "n", ":", "(", "n", "-=", "k", ")", "{"] ++ b.words ++ ["}"]
  { b with words := if x.isSome then ["'", label n, ":", "do", "{"] ++ inner ++ ["}"] else inner }

/-- The conditional and back edge occupy depths zero and one. -/
def shift (depth : Nat → Nat) : Option String → Nat → Nat
  | none, i => depth i + 2
  | some _, 0 => 2
  | some _, i + 1 => depth i + 3

def body? (ns : List String) (depth : Nat → Nat) : List (Instr Loc) → Option Text
  | [] => some ⟨[], 0, 0⟩
  | i :: is => do
    let first ← match _e : frame? i with
      | none => atom? ns depth i
      | some (name, bs) => (body? (name.toList ++ ns) (shift depth name) bs).map (enclose ns.length name)
    return first.then_ (← body? ns depth is)
termination_by is => sizeOf is
decreasing_by
  · simp_wf; omega
  · have := smaller _e; simp_wf; omega

def module? : Module Loc → Option String
  | [⟨.func f none (some ⟨[⟨(some n, .i32), _⟩, ⟨(some k, .i32), _⟩], []⟩)
        (none, [root, post]) [], _⟩] => do
    guard (f.desc == "f" && n.desc == "n" && k.desc == "k")
    let tail ← atom? [] (fun _ => 0) post
    guard (tail.words == copyK)
    let (name, bs) ← frame? root
    let body ← body? name.toList (fun i => 2 + 3 * i) bs
    guard (decide (2 + body.locals ≤ 2 ^ 32 ∧ body.depth < 2 ^ 32))
    let words := ["fn", "f", "(", "n", ":", "i32", ",", "k", ":", "i32", ")", "{"] ++
      (enclose 0 name body).words ++ copyK ++ ["}"]
    return String.ofList (words.flatMap fun s => s.toList ++ [' '])
  | _ => none

end Silmaril.Wasm.Wax.Full.Render.Guarded
