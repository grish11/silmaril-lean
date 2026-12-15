module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Core
public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Source (Site LoopSites Sites readLocal funcSign assignment)

/-- Only the first binding of a name is visible. Every admitted block has type [] → []. -/
inductive Visible (name : String) : List String → Nat → Prop where
  | here (ns) : Visible name (name :: ns) 0
  | there {ns i x} : x ≠ name → Visible name ns i → Visible name (x :: ns) (i + 1)

def branchTo (name : String) (z : Site) : Instr Loc :=
  Parse.mkI (.brIf ⟨name, z.left⟩ (readLocal "k" z.right)) z.whole

def namedBlock (name : String) (z : Site) (l : LoopSites) (bs : List (Instr Loc)) : Instr Loc :=
  Parse.mkI (.block (some ⟨name, z.left⟩) ⟨[], []⟩ ⟨[loop bs l], z.right⟩) z.whole

/-- The source derivation mentions no parser, allocator or numeric instruction. -/
inductive Arm : List String → Tree → List (Instr Loc) → Prop where
  | step {ns} : Arm ns .step []
  | exit {ns i name} (z) : Visible name ns i → Arm ns (.exit i) [branchTo name z]
  | before {ns i name p bs} (z) : Visible name ns i → p ≠ .step → Arm ns p bs →
      Arm ns (.before i p) (branchTo name z :: bs)
  | op {ns p bs} (a z) : Arm ns p bs → Arm ns (.op a p) (Slots.stmt (a, z) :: bs)
  | nest {ns q p is bs} (x z l) : Arm (x :: ns) q is → Arm ns p bs →
      Arm ns (.nest q p) (namedBlock x z l is :: bs)
  | bare {ns q p is bs} (l) : Arm ns q is → Arm ns p bs →
      Arm ns (.bare q p) (loop is l :: bs)

/-- The name and block sites are unused at a bare root. -/
def sourceRoot (w : Root) (x : String) (z : Site) (l : LoopSites) (bs : List (Instr Loc)) :=
  match w with
  | .wrapped => namedBlock x z l bs
  | .bare => loop bs l

def located (x : String) (bs : List (Instr Loc)) (post : Site) (l : Sites) (w : Root := .wrapped) : Module Loc :=
  [⟨.func ⟨"f", l.name⟩ none (some (funcSign l.n l.nParam l.k l.kParam))
    (none, [sourceRoot w x ⟨l.label, l.blockBody, l.block⟩ l.inner bs, assignment (.k, post)]) [], l.field⟩]

def Member (p : Tree) (m : Module Loc) (w : Root := .wrapped) : Prop :=
  ∃ x bs post l, Arm (w.names x) p bs ∧ m = located x bs post l w

/-- The production symbolic stack includes the unnamed conditional and the generated loop. -/
inductive Frames : List String → Resolve.Labels → Prop where
  | nil (rest) : Frames [] rest
  | push {ns rest} (x y) : y ∉ x :: ns → Frames ns rest →
      Frames (x :: ns) (none :: some y :: some x :: rest)

/-- Only a wrapped child extends the stack of source names. -/
inductive Stack : Trail → List String → Resolve.Labels → Prop where
  | base {ns ls} : Frames ns ls → Stack .base ns ls
  | bare {t ns ls} (y) : y ∉ ns → Stack t ns ls →
      Stack (.bare t) ns (none :: some y :: ls)
  | wrapped {t ns ls} (x y) : y ∉ x :: ns → Stack t ns ls →
      Stack (.wrapped t) (x :: ns) (none :: some y :: some x :: ls)

/-- Both production stack checkers require an empty result at each source target. -/
def Targets {α} (t : Trail) (n : Nat) (ls : List (List α)) : Prop :=
  ∀ i < n, ls[t.distance i]? = some []

abbrev Voids {α} := @Targets α .base

/-- Whole-module printer before the guarded fallback. The field printer is unchanged. -/
def fieldRender (m : Module Loc) : Render.R String := do
  pure (String.join (← m.mapM fun f => Render.field f.desc))

structure Accepted (text : String) (p : Tree) (m : Module Loc) (w : Root := .wrapped) : Prop where
  member : Member p m w
  string : parseString text = .ok m
  bytes : parseBytes text.toUTF8 = .ok m

structure Certified (p : Tree) (m : Module Loc) (w : Root := .wrapped) : Prop where
  lowered : ∃ t o, Lower.lowerModule m = .ok t ∧ Resolve.module_ {} t = .ok o ∧
    Pipeline.toOutput {} m = .ok o ∧ o.payload = payload p w
  project : Bridge.toCoreModule (payload p w) = .ok (core p w, {})
  compileCore : RoundTrip.compileCore m = .ok (core p w)
  checked : (Wasm.Validation.validate? (core p w)).isSome
  valid : Wasm.Validation.ModuleValid (core p w)
  inverse : readRoot w (core p w) = some p

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
