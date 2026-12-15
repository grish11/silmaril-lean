module

public import Silmaril.Semantics.BrookesRA.Carrier.Thms

/-! The four §7.2 interpretations. These operators do not assume monad laws. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA

open Classical
variable {L V X Y : Type} {M : Model}

def generate (P : Frame L V → X → Prop) {R : Set X} (small : R.Countable)
    (bound : ∀ t x, P t x → x ∈ R) : Behavior L V M X where
  accepts := saturate M P
  valid := close_valid
  stable := Close.step
  small := saturate_small small bound

def idle (a : View L) (μ : Memory L V) : Frame L V := ⟨a, [(μ, μ)], a⟩

def ret (x : X) : Behavior L V M X :=
  generate (fun t y => y = x ∧ ∃ a μ, t = idle a μ)
    (Set.countable_singleton x) (fun _ _ h => h.1)

def append (s t : Frame L V) : Frame L V := ⟨s.first, s.word ++ t.word, t.last⟩

def bindSeed (P : Behavior L V M X) (f : X → Behavior L V M Y)
    (u : Frame L V) (y : Y) : Prop :=
  ∃ s t x, P.accepts s x ∧ (f x).accepts t y ∧ s.last ≤ t.first ∧ u = append s t

def bind (P : Behavior L V M X) (f : X → Behavior L V M Y) : Behavior L V M Y :=
  generate (bindSeed P f) (P.small.biUnion (fun x _ => (f x).small)) (by
    rintro _ _ ⟨s, t, x, hs, ht, _⟩
    exact Set.mem_iUnion₂.mpr ⟨x, ⟨s, hs⟩, t, ht⟩)

def parallelSeed (P : Behavior L V M X) (Q : Behavior L V M Y)
    (u : Frame L V) (z : X × Y) : Prop :=
  ∃ s t, P.accepts s z.1 ∧ Q.accepts t z.2 ∧ Brookes.Shuffle s.word t.word u.word ∧
    infAt (opening u.word) s.first t.first u.first ∧ u.last = join s.last t.last

def parallel (P : Behavior L V M X) (Q : Behavior L V M Y) : Behavior L V M (X × Y) :=
  generate (parallelSeed P Q) (P.small.prod Q.small) (by
    rintro _ _ ⟨s, t, hs, ht, _⟩
    exact ⟨⟨s, hs⟩, t, ht⟩)

/-- A fresh release carries the input view updated only at its own location.
Validity of the output frame enforces strict progress and interval disjointness. -/
def writes (a : View L) (μ : Memory L V) (l : L) (v : V) (n : Message L V) : Prop :=
  n ∉ μ ∧ n.loc = l ∧ n.val = v ∧ n.view = Function.update a l n.time

def publish (a : View L) (μ : Memory L V) (n : Message L V) : Frame L V :=
  ⟨a, [(μ, insert n μ)], n.view⟩

def store (l : L) (v : V) : Behavior L V M Unit :=
  generate (fun t _ => ∃ a μ n, writes a μ l v n ∧ t = publish a μ n)
    Set.countable_univ (fun _ _ _ => Set.mem_univ _)

/-- Both read cases return the old value. The seed reads exactly at the
pointer. Rewind in C and A allows a later message to be acquired. -/
def rmwSeed (l : L) (φ : V → Option V) (t : Frame L V) (x : V) : Prop :=
  ∃ a μ n, n ∈ μ ∧ n.loc = l ∧ points a n ∧ n.val = x ∧
    match φ x with
    | none => t = idle a μ
    | some v => ∃ e, writes a μ l v e ∧ e.start = n.time ∧ t = publish a μ e

def rmw [Countable V] (l : L) (φ : V → Option V) : Behavior L V M V :=
  generate (rmwSeed l φ) Set.countable_univ (fun _ _ _ => Set.mem_univ _)

def load [Countable V] (l : L) : Behavior L V M V := rmw l (fun _ => none)

def exchange [Countable V] (l : L) (v : V) : Behavior L V M V := rmw l (fun _ => some v)

def fetchAdd [Countable V] [Add V] (l : L) (v : V) : Behavior L V M V :=
  rmw l (fun x => some (x + v))

def cas [Countable V] (l : L) (expected desired : V) : Behavior L V M V :=
  rmw l (fun x => if x = expected then some desired else none)

def included (P Q : Behavior L V M X) : Prop := ∀ t x, P.accepts t x → Q.accepts t x

end Silmaril.Semantics.BrookesRA
