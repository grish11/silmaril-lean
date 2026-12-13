module

public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Composition.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2.Order

public section

namespace Silmaril.Semantics.PwT.Fulfillment.MCA2

variable {P A B : Model} {rf ra rb : RF} {c d e : Event}

/-- With M7b retained as printed, S6a implies S6b. A blocker delays
the read and cannot be the same event. M7c is unnecessary. -/
theorem s6b_of_s6a (l : LabelUnion P A B) (h : Common P rf)
    (ord : S6a P A B rf) : S6b P A B rf :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.s6b_of_s6a l h ord

/-- Under M7c and the common constraints, the MCA2 sequential order
clauses are equivalent to the unconditional MCA1 delay bound. -/
theorem seq_iff_delay (l : LabelUnion P A B) (h : M7 P rf) :
    SequenceOrder P A B rf ↔ DelayOrder P A B :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.seq_iff_delay l h

/-- In particular, an explicit initializer before a left blocking write
cannot supply the right read, even if the blocker does not precede the read. -/
theorem excludes_earlier (s : S6b P A B rf) (hd : d ∈ A.events) (he : e ∈ B.events)
    (block : (A.label d).blocks (B.label e) = true) (cd : P.dep c d) : ¬ rf c e :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.excludes_earlier s hd he block cd

/-- A right read has at most one possible left source, even across
different proposals and without order from source to read. -/
theorem forward_unique {rf' : RF} (l : LabelUnion P A B)
    (h : Common P rf) (k : Common P rf') (s : S6b P A B rf) (t : S6b P A B rf')
    (hc : c ∈ A.events) (hd : d ∈ A.events) (he : e ∈ B.events)
    (ce : rf c e) (de : rf' d e) : c = d :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.forward_unique l h k s t hc hd he ce de

/-- On the given union with exact RF restriction and Common, P6a/b
recover global M7c exactly when both operands satisfy M7c. -/
theorem m7_iff_parallel (u : Union P A B) (l : LabelUnion P A B)
    (res : RespectsBoth rf A B ra rb) (h : Common P rf) :
    M7 P rf ↔ M7 A ra ∧ M7 B rb ∧ ParallelOrder P A B rf :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.m7_iff_parallel u l res h

/-- If each operand has a single owner, different tags force an
external source. This ownership hypothesis is separate from P6a/b. -/
theorem par_source_of_threads {α β : ThreadId} (u : Union P A B) (l : LabelUnion P A B)
    (left : ∀ i ∈ A.events, (A.label i).thread = α)
    (right : ∀ i ∈ B.events, (B.label i).thread = β)
    (h : Common P rf) (ord : ParallelOrder P A B rf)
    (de : rf d e) (diff : (P.label d).thread ≠ (P.label e).thread) : Source P d e :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.par_source_of_threads u l left right h ord de diff

end Silmaril.Semantics.PwT.Fulfillment.MCA2
