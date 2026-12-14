module

public import Silmaril.Semantics.BrookesRA.Trace.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Basic

/-! Table 2 of Dvir, Kammar and Lahav. Rewrites act on frames,
so application to a trace preserves its result by construction. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA

open Classical

variable {L V : Type}

def Message.weaker (n e : Message L V) : Prop :=
  n.valid ∧ e.valid ∧ n.loc = e.loc ∧ n.val = e.val ∧
    n.start = e.start ∧ n.time = e.time ∧ n.view ≤ e.view

def Message.dovetails (n e : Message L V) : Prop :=
  n.valid ∧ e.valid ∧ n.loc = e.loc ∧ n.time = e.start ∧ n.view ≤ e.view

def Message.absorbed (n e : Message L V) : Message L V := { e with start := n.start }

/-- Pull every pointer at the beginning of the segment to its end. -/
def pull (e : Message L V) (a : View L) : View L :=
  if a e.loc = e.start then Function.update a e.loc e.time else a

def mapMem (f : Memory L V → Memory L V) (w : Chronicle L V) : Chronicle L V :=
  w.map fun s => (f s.1, f s.2)

def Frame.pulled (t : Frame L V) (e : Message L V) : Frame L V :=
  ⟨pull e t.first,
    mapMem (fun μ => μ.image fun n => { n with view := pull e n.view }) t.word,
    pull e t.last⟩

/-- The suffix in Table 2 uses disjoint union at every snapshot. -/
def fresh (w : Chronicle L V) (ns : Memory L V) : Prop :=
  ∀ s ∈ w, Disjoint s.1 ns ∧ Disjoint s.2 ns

def addSuffix (w : Chronicle L V) (ns : Memory L V) : Chronicle L V :=
  mapMem (· ∪ ns) w

/-- Focus a change between transitions. The suffix may be empty (Fig. 15). -/
def outside (a b : View L) (u w : Chronicle L V) (ns : Memory L V) : Frame L V :=
  ⟨a, u ++ addSuffix w ns, b⟩

/-- Focus a change in the output of one transition and all later snapshots. -/
def inside (a b : View L) (u w : Chronicle L V) (μ ρ ns : Memory L V) : Frame L V :=
  ⟨a, u ++ (μ, ρ ∪ ns) :: addSuffix w ns, b⟩

inductive Generating : Frame L V → Frame L V → Prop where
  | loosen {a b u w n e} : Message.weaker n e → fresh w {n, e} →
      Generating (outside a b u w {e}) (outside a b u w {n})
  | expel {a b u w n e} : Message.dovetails n e → fresh w {n, e, n.absorbed e} →
      Generating (outside a b u w {n.absorbed e}) (outside a b u w {n, e})
  | condense {a b u w n e} : Message.dovetails n e → n.val = e.val → fresh w {n, e} →
      Generating (outside a b u w {n, e}) ((outside a b u w {n}).pulled e)

inductive Concrete : Frame L V → Frame L V → Prop where
  | word {a b u w} : Brookes.Rewrite u w → Concrete ⟨a, u, b⟩ ⟨a, w, b⟩
  | rewind {a b c w} : a ≤ b → Concrete ⟨b, w, c⟩ ⟨a, w, c⟩
  | forward {a b c w} : b ≤ c → Concrete ⟨a, w, b⟩ ⟨a, w, c⟩

inductive Abstract : Frame L V → Frame L V → Prop where
  | tighten {a b u w μ ρ n e} : Message.weaker n e →
      Disjoint ρ {n, e} → fresh w {n, e} →
      Abstract (inside a b u w μ ρ {n}) (inside a b u w μ ρ {e})
  | absorb {a b u w μ ρ n e} : Message.dovetails n e →
      Disjoint ρ {n, e, n.absorbed e} → fresh w {n, e, n.absorbed e} →
      Abstract (inside a b u w μ ρ {n, e}) (inside a b u w μ ρ {n.absorbed e})
  | dilute {a b u w μ ρ n e} : Message.dovetails n e → n.val = e.val →
      Disjoint ρ {n, e} → fresh w {n, e} →
      Abstract ((inside a b u w μ ρ {n}).pulled e) (inside a b u w μ ρ {n, e})

inductive Model where
  | null | generating | concrete | abstract
  deriving DecidableEq

def rewrite (M : Model) (s t : Frame L V) : Prop :=
  match M with
  | .null => False
  | .generating => Generating s t
  | .concrete => Generating s t ∨ Concrete s t
  | .abstract => Generating s t ∨ Concrete s t ∨ Abstract s t

/-- Each intermediate frame must be valid, including the seed. -/
inductive Close (M : Model) (P : Frame L V → Prop) : Frame L V → Prop where
  | seed {s} : Valid s → P s → Close M P s
  | step {s t} : Close M P s → rewrite M s t → Valid t → Close M P t

end Silmaril.Semantics.BrookesRA
