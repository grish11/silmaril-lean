module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Composition.Defs
public import Silmaril.Semantics.PwT.DraftInit.Defs

/-! # Replaying one conditional with two identical literal writes

The Leaky Semicolon, artifact draft, Fig. 1 and Lemma 7.2.
This fragment uses one thread and one location. There are no reads.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay

def program (a : DraftRead) (m : Expr) : Stmt :=
  let put := Stmt.write a.x .relaxed (.val 1)
  .ite m put put

def test (m : Expr) : Formula := (.eqEE m (.val 0) : Formula).neg

def action (a : DraftRead) (α : ThreadId) : Action := ⟨.store .plain .relaxed a.x 1, α⟩

def emptyRF : RF := fun _ _ => False

/-- Fig. 1 W1–W5 for the nonempty relaxed literal arm with value 1. -/
structure Literal (a : DraftRead) (α : ThreadId) (d : Event) (P : Model) : Prop where
  laws : a.LawsOn P
  events : P.events = [d]
  label : P.label d = action a α
  pre : a.EquivOn (P.pre d) (.eqEE (.val 1) (.val 1))
  transform : ∀ D p, a.EquivOn (P.transform D p) (writePT a.x (.val 1) P.enabled p)
  termination : a.EquivOn P.termination P.enabled

/-- Fig. 1 I1–I6. I3 is compared at every name, including off support. -/
structure IfRule (a : DraftRead) (g : Formula) (P A B : Model) : Prop where
  laws : a.LawsOn P
  union : Union P A B
  labels : LabelUnion P A B
  pre : ∀ n, a.EquivOn (P.pre n) ((g.conj (A.pre n)).disj (g.neg.conj (B.pre n)))
  transform : ∀ D p, a.EquivOn (P.transform D p) (choose g (A.transform D) (B.transform D) p)
  termination : a.EquivOn P.termination
    ((g.conj A.termination).disj (g.neg.conj B.termination))

/-- Statement membership restricted to one IF and the two singleton
WRITE witnesses. The two indices record the names chosen at the leaves. -/
inductive Derives (a : DraftRead) (α : ThreadId) : Stmt → Event → Event → Model → Prop where
  | ite {m d e P} (input : m = .reg a.r ∨ m = .val 1)
      (left : Literal a α d (a.initWrite α d 1)) (right : Literal a α e (a.initWrite α e 1))
      (split : IfRule a (test m) P (a.initWrite α d 1) (a.initWrite α e 1)) :
      Derives a α (program a m) d e P

/-- Empty strict order, with the literal store effect at every index. -/
def result (a : DraftRead) (α : ThreadId) (es : List Event) (k : Event → Formula) : Model :=
  Model.ofNamed es (fun _ => action a α) (fun _ _ => False)
    (fun _ h => h) (fun h _ => h) k (fun _ => writePT a.x (.val 1) .tt) .tt

def branch (a : DraftRead) (α : ThreadId) (m : Expr) (d e : Event) : Model :=
  result a α (if d = e then [d] else [d, e]) fun n =>
    if n = d then (if n = e then .tt else test m) else if n = e then (test m).neg else .ff

/-- Real write 0 and the fresh left and right copies 1 and 2. -/
def extended (a : DraftRead) (α : ThreadId) (m : Expr) : Model :=
  result a α [0, 1, 2] fun n =>
    if n = 0 then (branch a α m 0 0).pre n else (branch a α m 1 2).pre n

/-- Check the assembly in Lemma 7.2 for this one split. Singleton po
is identity, so the IF union has empty strict part. Index independence
makes the direction of transformer reindexing immaterial here. -/
structure Witness (a : DraftRead) (α : ThreadId) (m : Expr)
    (F : Presentation a (extended a α m)) : Prop where
  merged : Derives a α (program a m) 0 0 (branch a α m 0 0)
  replayed : Derives a α (program a m) 1 2 (branch a α m 1 2)
  originalComplete : a.CompleteOn (branch a α m 0 0)
  fresh : ∀ e ∈ (branch a α m 1 2).events, e ∉ (branch a α m 0 0).events
  union : Union (extended a α m) (branch a α m 0 0) (branch a α m 1 2)
  labels : LabelUnion (extended a α m) (branch a α m 0 0) (branch a α m 1 2)
  pre : ∀ n, (extended a α m).pre n = if n ∈ (branch a α m 0 0).events
    then (branch a α m 0 0).pre n else (branch a α m 1 2).pre n
  transform : ∀ D D' p, (extended a α m).transform D p = (branch a α m 0 0).transform D' p
  termination : (extended a α m).termination = (branch a α m 0 0).termination
  dep : ∀ d e, (extended a α m).dep d e ↔ (branch a α m 0 0).dep (F.merge d) (F.merge e)
  poUnion : ∀ d e, F.po d e ↔ (a.initWrite α 1 1).dep d e ∨ (a.initWrite α 2 1).dep d e
  po : ∀ d e, F.po d e ↔ (branch a α m 1 2).dep d e
  origin : ∀ e ∈ (extended a α m).events, F.merge e = 0

end Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay
