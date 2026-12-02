module

public import Batteries.Data.List.Basic
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context


abbrev World := Sparse.State → Sparse.State → Prop
abbrev Environment := List (String × (Source.Result × Source.Result))

/-- Free names of the existing expression syntax. Repetitions do not affect
the coverage condition. The binder scopes only over the let body. -/
@[expose] def freeNames : Source.Expr → List String
  | .var x => [x]
  | .val _ | .place _ | .initCall | .alloc _ => []
  | .endCall e | .deref e _ | .ref e | .copy e | .free e | .fork e => freeNames e
  | .call a b | .proj a b | .conc a b | .binOp _ a b | .write a b | .retag a b _ _ _ _
    | .whileE a b => freeNames a ++ freeNames b
  | .letE binder rhs body => freeNames rhs ++ (freeNames body).filter (fun x => binder != some x)
  | .caseE test arms => freeNames test ++ arms.attach.flatMap (fun arm => freeNames arm.val)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem arm.property; omega)

/-- Environments contain closed results. The first entry at a name wins.
Repeated substitution is simultaneous on free occurrences because inserted
results themselves contain no free variables. -/
@[expose] def close (entries : List (String × Source.Result)) (e : Source.Expr) : Source.Expr :=
  entries.foldl (fun body entry => body.subst entry.1 entry.2) e

@[expose] def side (pick : Source.Result × Source.Result → Source.Result) (env : Environment) :=
  env.map (fun (name, results) => (name, pick results))

@[expose] def without (binder : Option String) (env : Environment) : Environment :=
  env.filter (fun entry => binder != some entry.1)

/-- Installation replaces any old assignment to the bound name. -/
@[expose] def install (binder : Option String) (results : Source.Result × Source.Result)
    (env : Environment) : Environment :=
  without binder env ++ binder.toList.map (fun name => (name, results))

/-- Each entry supplies related closed results. All the requested free
names must be supplied by the environment. -/
structure RelatedEnv (rel : ResultRel) (names : List String) (env : Environment) : Prop where
  entries : ∀ x ∈ env, rel x.2.1 x.2.2
  covers : ∀ x ∈ names, x ∈ env.map Prod.fst

/-- Bounded lockstep simulation in the actual no-fork primitive runtime.
Positive indices expose paired returns or physical progress and a match for
every target step, at a smaller index. The world holds even at index zero. -/
@[expose] def MatchAt (target source : Program) (world : World) (rel : ResultRel) :
    Nat → Source.Expr → Sparse.State → Source.Expr → Sparse.State → Prop
  | 0, _, t, _, s => world t s
  | n + 1, a, t, b, s => world t s ∧
      ((∃ v w, a.toResult = some v ∧ b.toResult = some w ∧ rel v w) ∨
        (a.toResult = none ∧ b.toResult = none ∧
          (∃ a' t', Source.PrimStep (Entry.Scheduled.Head target) a t a' t' []) ∧
          (∀ {a' t'}, Source.PrimStep (Entry.Scheduled.Head target) a t a' t' [] →
            ∃ b' s', Source.PrimStep (Entry.Scheduled.Head source) b s b' s' [] ∧
              MatchAt target source world rel n a' t' b' s')))

abbrev Closed (target source : Program) (world : World) (rel : ResultRel) (a b : Source.Expr) :=
  ∀ (n : Nat) t s, world t s → MatchAt target source world rel n a t b s

/-- A pair of closed evaluation frames must resume from related results
by checked primitive reductions into a related continuation. While
the hole runs, the generic rule derives focus from the physical semantics. -/
structure FrameRule (target source : Program) (world : World) (rel : ResultRel)
    (k l : Source.Frame) : Prop where
  resume : ∀ {v w t s}, rel v w → world t s →
    ∃ a b t' s',
      Source.PrimStep (Entry.Allocation.Head target) (k.fill v.toExpr) t a t' [] ∧
      Source.PrimStep (Entry.Scheduled.Head source) (l.fill w.toExpr) s b s' [] ∧
      ∀ n, MatchAt target source world rel n a t' b s'

/-- Open terms are tested under every related environment that closes their
free names, at every step index and every state satisfying the world. -/
@[expose] def Open (target source : Program) (world : World) (rel : ResultRel) (a b : Source.Expr) : Prop :=
  ∀ env, RelatedEnv rel (freeNames a ++ freeNames b) env →
    Closed target source world rel (close (side Prod.fst env) a) (close (side Prod.snd env) b)

/-- Closing an open evaluation frame commutes with plugging its hole.
The frame can require related assignments to its own free names and must
then dispatch related results according to the closed frame law. -/
structure OpenFrameRule (target source : Program) (world : World) (rel : ResultRel)
    (k l : Source.Frame) where
  names : List String
  targetFrame : Environment → Source.Frame
  sourceFrame : Environment → Source.Frame
  supports : ∀ a b x, x ∈ freeNames a ++ freeNames b ++ names →
    x ∈ freeNames (k.fill a) ++ freeNames (l.fill b)
  closeTarget : ∀ env a, close (side Prod.fst env) (k.fill a) =
    (targetFrame env).fill (close (side Prod.fst env) a)
  closeSource : ∀ env b, close (side Prod.snd env) (l.fill b) =
    (sourceFrame env).fill (close (side Prod.snd env) b)
  frame : ∀ env, RelatedEnv rel names env → FrameRule target source world rel (targetFrame env) (sourceFrame env)

abbrev OpenFrames (target source : Program) (world : World) (rel : ResultRel)
    (k l : List Source.Frame) : Prop :=
  List.Forall₂ (fun a b => Nonempty (OpenFrameRule target source world rel a b)) k l

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
