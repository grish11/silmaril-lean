module

public import Silmaril.SSA.RARelease.Thms

/-! General chronicles for Dvir, Kammar and Lahav's concrete store and
closed bind (full ESOP 2024 paper, §§6.3–6.5). The first-order read
prefix uses the model from `RADKL`. -/

@[expose] public section

namespace SSA.RARelease.Traces

open RADKL

variable {n : ℕ} {V X Y : Type}

/-- Adjoin environment messages to both sides of every transition in a suffix. -/
noncomputable def adjoin (ms : List (Msg n V)) (xs : List (Transition n V)) :
    List (Transition n V) :=
  letI := Classical.decEq (Msg n V)
  xs.map (fun u => (ms.toFinset ∪ u.1, ms.toFinset ∪ u.2))

def Fresh (ms : List (Msg n V)) (xs : List (Transition n V)) : Prop :=
  ∀ m ∈ ms, ∀ u ∈ xs, m ∉ u.1 ∧ m ∉ u.2

/-- Generating and concrete rewrites on general traces (Table 1).
In Condense, even the prefix before the environment message is pulled. -/
inductive Rule : Trace n V → Trace n V → Prop
  | stutter {a xs ys w μ} : Rule ⟨a, xs ++ ys, w⟩ ⟨a, xs ++ (μ, μ) :: ys, w⟩
  | mumble {a xs ys w μ θ ρ} :
      Rule ⟨a, xs ++ (μ, θ) :: (θ, ρ) :: ys, w⟩ ⟨a, xs ++ (μ, ρ) :: ys, w⟩
  | rewind {a b xs w} (le : b ≤ a) : Rule ⟨a, xs, w⟩ ⟨b, xs, w⟩
  | forward {w z a xs} (le : w ≤ z) : Rule ⟨a, xs, w⟩ ⟨a, xs, z⟩
  | loosen {a xs ys w} (e d : Msg n V) (fresh : Fresh [e, d] ys)
      (loc : d.loc = e.loc) (val : d.val = e.val) (lo : d.start = e.start)
      (hi : d.time = e.time) (le : d.view ≤ e.view) :
      Rule ⟨a, xs ++ adjoin [e] ys, w⟩ ⟨a, xs ++ adjoin [d] ys, w⟩
  | expel {a xs ys w} (d e : Msg n V) (dov : Dovetail d e)
      (fresh : Fresh [d, e, {e with start := d.start}] ys) :
      Rule ⟨a, xs ++ adjoin [{e with start := d.start}] ys, w⟩ ⟨a, xs ++ adjoin [d, e] ys, w⟩
  | condense {a xs ys w} (d e : Msg n V) (dov : Dovetail d e) (val : d.val = e.val)
      (fresh : Fresh [d, e] ys) :
      Rule ⟨a, xs ++ adjoin [d, e] ys, w⟩ (Trace.pulled ⟨a, xs ++ adjoin [d] ys, w⟩ e)

abbrev Beh (n : ℕ) (V X : Type) := Trace n V → X → Prop

/-- Least rewrite closure restricted to valid traces. -/
inductive Close (R : Trace n V → Trace n V → Prop) (P : Beh n V X) : Beh n V X
  | seed {t x} (ok : t.Valid) (hit : P t x) : Close R P t x
  | step {t u x} (hit : Close R P t x) (rule : R t u) (ok : u.Valid) : Close R P u x

def bind (P : Beh n V X) (K : X → Beh n V Y) : Beh n V Y :=
  Close Rule fun t y => ∃ s u x, P s x ∧ K x u y ∧ s.last ≤ u.first ∧
    t = ⟨s.first, s.steps ++ u.steps, u.last⟩

/-- Primitive release of §6.3. Trace validity enforces interval vacancy,
strict advance at the location, and the causal invariants. -/
noncomputable def store (i : Fin n) (v : V) : Beh n V Unit :=
  letI := Classical.decEq (Msg n V)
  Close Rule fun t _ => ∃ μ m, t.steps = [(μ, insert m μ)] ∧ m ∉ μ ∧
    m.loc = i ∧ m.val = v ∧ m.view = t.last ∧ t.last = Function.update t.first i m.time

/-- Embed the concrete read-only denotation as identity transitions. -/
def reads (p : Code n V X) : Beh n V X :=
  fun t x => ∃ a xs w, t = diagonal a xs w ∧ RADKL.denote p a xs w x

noncomputable def releases (r : X) : List (Fin n × V) → Beh n V X
  | [] => reads (.ret r)
  | (i, v) :: rest => bind (store i v) fun _ => releases r rest

/-- Branching reads, then the selected stores and ground result. -/
noncomputable def concrete (p : Program n V X) : Beh n V X :=
  bind (reads p) fun z => releases z.result z.writes

/-- The retroactive presentation of abstract closure from DKL Lemma 7.4. -/
noncomputable def abstractDen (p : Program n V X) : Beh n V X :=
  Close AbstractStep (concrete p)

/-- Quantify over all chronicles, delimiter views and returned values. -/
def Incl (P Q : Beh n V X) : Prop := ∀ t x, P t x → Q t x

end SSA.RARelease.Traces
