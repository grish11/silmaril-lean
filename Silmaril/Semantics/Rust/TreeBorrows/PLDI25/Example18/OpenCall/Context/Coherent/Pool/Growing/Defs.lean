module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing

open OpenCall (Program ResultRel seq)

/-- An ordinary slot keeps its coherent witness. A pending peer certifies
the parent after the poison-producing fork and the child at any still
fresh index. The parent retains its rank at birth. -/
inductive At {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (size i rank : Nat) (t s : Sparse.State) :
    Thread → Thread → Prop where
  | ordinary {a b} : SlotRelated (slots i) rank a b t s → At slots size i rank t s a b
  | pending {pt ps ct cs : Source.Expr} :
      SlotRelated (slots i) rank (.inl (seq (.val [.poison]) pt)) (.inl (seq (.val [.poison]) ps)) t s →
      (∀ j, size ≤ j → ∃ childRank, SlotRelated (slots j) childRank (asThread ct) (asThread cs) t s) →
      At slots size i rank t s (.inl (seq (.fork ct) pt)) (.inl (seq (.fork cs) ps))

@[expose] def Related {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) (r : Nat → Nat) (t s : Example18.Pool) : Prop :=
  t.threads.length = s.threads.length ∧
    ∀ i a b, t.threads[i]? = some a → s.threads[i]? = some b →
      At slots t.threads.length i (r i) t.state s.state a b

/-- Finite return matching can finish the source later. For fair rounds,
a source slot still active at a boundary must have a target to select. -/
@[expose] def Synchronous {target source : Program} {observe : ResultRel}
    (slots : Nat → Component target source observe) : Prop :=
  ∀ {i r a b t s v}, (slots i).sim.related r (a,t) (b,s) → a.toResult = some v →
    ∃ w, b.toResult = some w

/-- Give a newly appended child its initial rank at its actual index. -/
@[expose] def register (r : Nat → Nat) (fresh rank : Nat) (j : Nat) : Nat :=
  if j = fresh then rank else r j

/-- Safety and observations at original and appended slots, and fair
divergence on the actual growing pools. -/
@[expose] def Adequacy (target source : Program) (observe : ResultRel) (t s : Example18.Pool) : Prop :=
  Entry.Interleaved.FinitePools.Fork.Finite.Safe target t ∧
  (∀ {schedule : List Nat} {last : Example18.Pool} {i : Nat} {value : Source.Result}, Entry.Interleaved.FinitePools.Fork.Finite.Steps target t schedule last →
    last.threads[i]? = some (.inr value) →
    ∃ (js : List Nat) (s' : Example18.Pool) (w : Source.Result), Entry.Interleaved.FinitePools.Fork.Finite.Steps source s js s' ∧
      s'.threads[i]? = some (.inr w) ∧ observe value w) ∧
  ((∃ run : Entry.Interleaved.FinitePools.Fork.Fair.Run target t, run.Fair) →
    ∃ run : Entry.Interleaved.FinitePools.Fork.Fair.Run source s, run.Fair)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing
