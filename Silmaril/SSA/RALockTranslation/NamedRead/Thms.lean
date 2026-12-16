module

public import Silmaril.SSA.RALockTranslation.GlobalAlias.Thms
import Silmaril.Proofs.SSA.RALockTranslation.NamedRead

/-! Readable messages in a full reserved critical section of
Neel Krishnaswami's named RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ x : A} {H : Hist A (Val A)} {U T V : View A} {t : ℕ}
  {v : Val A} {F : Finset L} {B : Finset A}
  {w z : WStore A (Val A)} {y : WStore A (Val A) × Free L}

/-- An uninterrupted named critical read selects one message
visible after acquisition. Both keys see its published view
after release. The free bits and all histories are unchanged. -/
theorem named_read_store (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H))
    (ex : (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x)) (w, Free.some F) B v y) :
    i ∈ F ∧ y.2 = Free.some F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) ∧
      y.1.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) :=
  Proofs.named_read_store ne hu ht hx ex

/-- Every readable message after merging the two views has an
actual complete acquisition, read and release. -/
theorem named_read_message (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H))
    (hi : i ∈ F) (le : (U ⊔ T).ts x ≤ t) (hit : H.msg t = some (v, V)) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧
      z.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) ∧
      (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
        (w, Free.some F) {n, m} v (z, Free.some F) :=
  Proofs.named_read_message ne hu ht hx hi le hit D

/-- Exact reply and final store test, up to the spelling of the
temporary binders. The only premise on the history is its presence. -/
theorem named_read_iff (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ B, Disjoint B D ∧ (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
      (w, Free.some F) B v y) ↔
    i ∈ F ∧ y.2 = Free.some F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) ∧
      y.1.val = (w.val.put τ (some (.view (U ⊔ T ⊔ V)))).put (g.key i) (some (.view (U ⊔ T ⊔ V))) :=
  Proofs.named_read_iff ne hu ht hx D

omit [Infinite A] in
/-- Well-formedness supplies an actual message at the merged
timestamp. The other slots need not all be occupied. -/
theorem merged_message (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) :
    H.msg ((U ⊔ T).ts x) ≠ none :=
  Proofs.merged_message hu ht hx

/-- Given the view and history cells, the free bit precisely
characterizes possible uninterrupted completion. -/
theorem named_read_completes (ne : τ ≠ g.key i) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val (g.key i) = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ v B y, Disjoint B D ∧ (lockMachine g.locks).Exits (reservedBlock g τ [i] [i] (headRead x))
      (w, Free.some F) B v y) ↔ i ∈ F :=
  Proofs.named_read_completes ne hu ht hx D

end SSA.RALockTranslation
