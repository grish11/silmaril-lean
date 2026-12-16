module

public import Silmaril.SSA.AssertionPowerset.Framed.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Framed.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open Silmaril.Relational.UB
open SSA.SepAlg

universe u
variable {H X Y : Type u} [SSA.SepAlg H]
    {S S' : Set H} {c d : Beh H X} {Q Q' : Post H X} {R : Post H Y}
    {k l : X → Beh H Y}

theorem star_wand (P F R : Set H) : star P F ⊆ R ↔ P ⊆ wand F R :=
  Proofs.star_wand P F R

theorem agree_iff (S : Set H) (c d : Beh H X) :
    Agree S c d ↔ ∀ w ∈ star S Set.univ, c w = d w :=
  Proofs.agree_iff S c d

theorem triple_mono (hc : Triple S c Q) (hp : S' ⊆ S) (hq : ∀ x, Q x ⊆ Q' x) :
    Triple S' c Q' :=
  Proofs.triple_mono hc hp hq

theorem triple_ret (Q : Post H X) (x : X) : Triple (Q x) (ret x) Q :=
  Proofs.triple_ret Q x

/-- (M3) Both parts of the computation preserve the very same frame. -/
theorem triple_seq (hc : Triple S c Q) (hk : ∀ x, Triple (Q x) (k x) R) :
    Triple S (seq c k) R :=
  Proofs.triple_seq hc hk

/-- (M4) Agreement of the suffix is needed only on framed prefix results. -/
theorem agree_seq (hc : Triple S c Q) (eq : Agree S c d)
    (next : ∀ x, Agree (Q x) (k x) (l x)) : Agree S (seq c k) (seq d l) :=
  Proofs.agree_seq hc eq next

theorem triple_frame (hc : Triple S c Q) (F : Set H) :
    Triple (star S F) c (fun x => star (Q x) F) :=
  Proofs.triple_frame hc F

theorem agree_frame (eq : Agree S c d) (F : Set H) : Agree (star S F) c d :=
  Proofs.agree_frame eq F

theorem equal_frame (eq : Equal S c d Q) (F : Set H) :
    Equal (star S F) c d (fun x => star (Q x) F) :=
  Proofs.equal_frame eq F

theorem equal_seq (eq : Equal S c d Q) (next : ∀ x, Equal (Q x) (k x) (l x) R) :
    Equal S (seq c k) (seq d l) R :=
  Proofs.equal_seq eq next

theorem triple_iUnion {I : Type*} (P : I → Set H) :
    Triple (⋃ i, P i) c Q ↔ ∀ i, Triple (P i) c Q :=
  Proofs.triple_iUnion P

theorem equal_iUnion {I : Type*} (P : I → Set H) :
    Equal (⋃ i, P i) c d Q ↔ ∀ i, Equal (P i) c d Q :=
  Proofs.equal_iUnion P

/-- Relative extensionality on both typed sides, testing all frames. -/
theorem equal_iff_tests :
    Equal S c d Q ↔ Triple S c Q ∧ Triple S d Q ∧
      ∀ w ∈ star S Set.univ, ∀ p : X × H,
        Catastrophic.wp (· ≠ p) (c w) ↔ Catastrophic.wp (· ≠ p) (d w) :=
  Proofs.equal_iff_tests

end Silmaril.SSA.AssertionPowerset
