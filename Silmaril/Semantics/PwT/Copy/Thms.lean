module

public import Silmaril.Semantics.PwT.Copy.Defs
public import Silmaril.Semantics.PwT.Examples.Thms
import Silmaril.Proofs.Semantics.PwT.Copy

public section

namespace Silmaril.Semantics.PwT

/-! ## Witnesses for the full Coq statement rules -/

theorem Copy.read (c : Copy) :
    Read c.load c.thread c.reg .relaxed c.src (fun _ => c.loaded) (fun _ => .tt) :=
  Proofs.Semantics.PwT.Copy.read c

theorem Copy.write (c : Copy) :
    Write c.store c.thread c.dst (.reg c.reg) .relaxed (fun _ => c.stored) :=
  Proofs.Semantics.PwT.Copy.write c

theorem Copy.pair_dep (c : Copy) (b : Bool) (d e : Event) :
    (c.pair b).dep d e ↔ Copy.edge b d e :=
  Proofs.Semantics.PwT.Copy.pair_dep c b d e

theorem Copy.pair_seq (c : Copy) (b : Bool) : Seq (c.pair b) c.load c.store :=
  Proofs.Semantics.PwT.Copy.pair_seq c b

theorem Copy.pair_denotes (c : Copy) (b : Bool) : Denotes c.thread c.stmt (c.pair b) :=
  Proofs.Semantics.PwT.Copy.pair_denotes c b

theorem Copy.initialized_dep (c : Copy) (i : Value) (b : Bool) (d e : Event) :
    (c.initialized i b).dep d e ↔ Copy.edge b d e :=
  Proofs.Semantics.PwT.Copy.initialized_dep c i b d e

theorem Copy.initialized_seq (c : Copy) (i : Value) (b : Bool) :
    Seq (c.initialized i b) (literalWrites [0] c.thread c.src i) (c.pair b) :=
  Proofs.Semantics.PwT.Copy.initialized_seq c i b

theorem Copy.initialized_denotes (c : Copy) (i : Value) (b : Bool) :
    Denotes c.thread (c.prefixed i) (c.initialized i b) :=
  Proofs.Semantics.PwT.Copy.initialized_denotes c i b

/-! ## Discharging the store precondition -/

theorem Copy.pair_labels (c : Copy) (b : Bool) :
    (c.pair b).label 1 = c.readLabel ∧ (c.pair b).label 2 = c.writeLabel :=
  Proofs.Semantics.PwT.Copy.pair_labels c b

/-- The exact pointwise formula, including the Q premise inside R4. -/
theorem Copy.store_pre (c : Copy) (b : Bool) (w : World) :
    ((c.pair b).pre 2).Holds w ↔
      ((w.q c.src → c.loaded = w.ereg 1 ∨ (b = false ∧ w.loc c.src = w.ereg 1)) →
        w.ereg 1 = c.stored) :=
  Proofs.Semantics.PwT.Copy.store_pre c b w

/-- With a free event register, even a mismatched store has a satisfying world. -/
theorem Copy.store_satisfiable (c : Copy) (b : Bool) : ((c.pair b).pre 2).Satisfiable :=
  Proofs.Semantics.PwT.Copy.store_satisfiable c b

/-- Label consistency fixes the read's event register, but imposes no edge. -/
theorem Copy.store_consistent_iff (c : Copy) (b : Bool) :
    (c.pair b).Consistent ((c.pair b).pre 2) ↔ c.loaded = c.stored :=
  Proofs.Semantics.PwT.Copy.store_consistent_iff c b

/-- Under the §4.5 Q assumption, bind the read's event register universally.
A single world with a false antecedent cannot establish this result. -/
theorem Copy.bound_store_pre (c : Copy) (b : Bool) (w : World) (q : w.q c.src = true) :
    (∀ z, ((c.pair b).pre 2).Holds (w.setEReg 1 z)) ↔
      c.loaded = c.stored ∧ (b = true ∨ w.loc c.src = c.stored) :=
  Proofs.Semantics.PwT.Copy.bound_store_pre c b w q

/-- S5 always uses the full left support, even in the edge-free witness. -/
theorem Copy.pair_term (c : Copy) (b : Bool) (w : World) :
    (c.pair b).termination.Holds w ↔
      ((w.q c.src → c.loaded = w.ereg 1) → w.ereg 1 = c.stored) :=
  Proofs.Semantics.PwT.Copy.pair_term c b w

/-- The initializer discharges Q and fixes the local value of the source. -/
theorem Copy.initialized_store_pre (c : Copy) (i : Value) (b : Bool) (w : World) :
    ((c.initialized i b).pre 2).Holds w ↔
      (c.loaded = w.ereg 1 ∨ (b = false ∧ i = w.ereg 1) → w.ereg 1 = c.stored) :=
  Proofs.Semantics.PwT.Copy.initialized_store_pre c i b w

/-- Full Coq completeness of the specified three-event witness. -/
theorem Copy.initialized_complete_iff (c : Copy) (i : Value) (b : Bool) :
    (c.initialized i b).Complete ↔ c.loaded = c.stored ∧ (b = true ∨ i = c.stored) :=
  Proofs.Semantics.PwT.Copy.initialized_complete_iff c i b

/-! ## Exclusions for arbitrary derivations -/

/-- Coq keeps Q free. No result of a bare read followed by a write can be
complete, regardless of the labels, guards, order or size of the result. -/
theorem Copy.bare_incomplete (c : Copy) {P : Model} (h : Denotes c.thread c.stmt P) :
    ¬ P.Complete :=
  Proofs.Semantics.PwT.Copy.bare_incomplete c h

theorem Copy.initialized_observes (c : Copy) (i : Value) (b : Bool) :
    c.Observes (c.initialized i b) 1 2 :=
  Proofs.Semantics.PwT.Copy.initialized_observes c i b

/-- For distinct locations, every complete derivation with the observed
single read and destination write satisfies the same value/edge constraint.
No specific initializer guard, support list or order is assumed. -/
theorem Copy.initialized_necessary (c : Copy) (i : Value) (distinct : c.src ≠ c.dst)
    {P : Model} {d e : Event} (h : Denotes c.thread (c.prefixed i) P) (full : P.Complete)
    (obs : c.Observes P d e) :
    c.loaded = c.stored ∧ (P.dep d e ∨ i = c.stored) :=
  Proofs.Semantics.PwT.Copy.initialized_necessary c i distinct h full obs

/-- Exact existence criterion at distinct locations for the one-read observation.
The Boolean records presence of the read-to-write edge only. -/
theorem Copy.possible_iff (c : Copy) (i : Value) (b : Bool) (distinct : c.src ≠ c.dst) :
    (∃ (P : Model) (d e : Event), Denotes c.thread (c.prefixed i) P ∧ P.Complete ∧
      c.Observes P d e ∧ (P.dep d e ↔ b = true)) ↔
      c.loaded = c.stored ∧ (b = true ∨ i = c.stored) :=
  Proofs.Semantics.PwT.Copy.possible_iff c i b distinct

end Silmaril.Semantics.PwT
