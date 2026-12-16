module

public import Silmaril.SSA.PowersetFlowcharts.Guard.Defs
import Silmaril.Proofs.SSA.PowersetFlowcharts.Separate

/-! # C3 with a guard whose interpretation can vary

New proofs for Neel Krishnaswami's powerset question (§7.4). Repetition
is valid at the given guard for every unit specification. Derivability
already fails for one family using only emp and existential quantification.
The four fixed heap instructions are available in intermediate terms.
-/

public section

namespace Silmaril.SSA.PowersetFlowcharts.Guard

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H]

theorem entry_iff (K : Contract H Unit) (w : H) :
    w ∈ entry K ↔ w = emp ∧ ∃ i, emp ∈ K.pre i ∧ K.post i () ⊆ {emp} :=
  Proofs.entry_iff K w

/-- One fixed assertion formula suffices when the ghost sort varies. -/
theorem entry_keep (G : Type) : entry (keep (H := H) G) = ⋃ _ : G, {emp} :=
  Proofs.entry_keep G

variable (D : HeapTheory.Data) [DecidableEq D.Loc]
  (K : Contract D.State Unit) (c : Beh D.State Unit)

/-- I2 for the whole signature reduces to the extra symbol alone. -/
theorem valid_iff : (spec D K c).Valid ↔ ∀ i, Triple (K.pre i) c (K.post i) :=
  Proofs.valid_iff D K c

/-- In this interpretation of the sort, literally every action is possible. -/
theorem valid_empty : (spec D (keep Empty) c).Valid :=
  (valid_iff D _ c).mpr fun i => Empty.elim i

/-- There are also interpretations in which the guard holds and the call returns. -/
theorem valid_ret (G : Type) : (spec D (keep G) (ret ())).Valid :=
  (valid_iff D _ _).mpr fun _ => triple_ret (fun _ => {emp}) ()

/-- The guarded equation holds for every valid unit instruction and contract. -/
theorem equivalent (ok : (spec D K c).Valid) :
    (spec D K c).Equivalent (once D) (twice D) (fun _ _ => entry K) (fun _ _ => {emp}) :=
  Proofs.equivalent D K c ok

open PowersetC1.Finite in
/-- Each endpoint has a finite typing, even before checking the implementation. -/
theorem finite_typings :
    Typing (spec D K c) (I := Unit) (once D) (fun _ _ _ => entry K) (fun _ _ _ => {emp}) ∧
    Typing (spec D K c) (I := Unit) (twice D) (fun _ _ _ => entry K) (fun _ _ _ => {emp}) :=
  Proofs.finite_typings D K c

variable (l : D.Loc) (v : D.Val) {G : Type} {c}

/-- Any extra signature equations must survive the displayed test of
derivability. The test changes only the added unit instruction. -/
theorem separates (i : G) {A : (spec D (keep G) c).Schemas}
    (ok : (replace (spec D (keep G) c) (insertCell D (keep G) c l v)).Models
      (transport (insertCell D (keep G) c l v) A)) {fr : Bool} :
    ¬ (spec D (keep G) c).EqDer A false fr ⟨once D, .unit, .unit⟩ ⟨twice D, .unit, .unit⟩
      (entry (keep G)) (fun _ => {emp}) :=
  Proofs.separates D l v i ok

include l v

/-- The control rules prove repetition precisely when the guard is empty,
even allowing arbitrary intermediate loops, predicates, covers and framing. -/
theorem proves_iff :
    (spec D (keep G) c).Proves (spec D (keep G) c).noSchemas false (once D) (twice D)
      (fun _ _ => entry (keep G)) (fun _ _ => {emp}) ↔ IsEmpty G :=
  Proofs.proves_iff D l v

/-- The same sharp boundary for a single finite proof with effectful
simulation and admissible structural framing. -/
theorem finite_iff :
    PowersetFrame.Free (spec D (keep G) c) (fun _ _ _ _ => False) true (I := Unit)
      (once D) (twice D) (fun _ _ _ => entry (keep G)) (fun _ _ _ => {emp}) ↔ IsEmpty G :=
  Proofs.finite_iff D l v

/-- No uniform completeness implication for this formula across sort
interpretations. Even a family of separate control proofs is impossible. -/
theorem counterexample :
    (∀ G c, (spec D (keep G) c).Valid →
      (spec D (keep G) c).Equivalent (once D) (twice D)
        (fun _ _ => entry (keep G)) (fun _ _ => {emp})) ∧
    ¬ (∀ G c, (spec D (keep G) c).Valid →
      (spec D (keep G) c).Proves (spec D (keep G) c).noSchemas false (once D) (twice D)
        (fun _ _ => entry (keep G)) (fun _ _ => {emp})) :=
  ⟨fun G c => equivalent D (keep G) c, fun h =>
    ((proves_iff D l v).mp (h Unit (ret ()) (valid_ret D Unit))).false ()⟩

end Silmaril.SSA.PowersetFlowcharts.Guard
