module

public import Silmaril.SSA.RALockTranslation.Compare.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Limits

/-! Limits of the index and assertion language of Neel Krishnaswami's
original RA view locks, §§9.4(d), 11.4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]

/-- Indexing exact lock parts by *every* possible view key fails even
functionality. The same heap with two zero views admits both answers. -/
theorem indexed_not_functional (G : Set (Heap A)) (hG : G.Nonempty)
    (F : Fam A A (WStore A (Val A))) (hf : ∀ l, pre l G ⊆ F.sat l) : ¬ F.Functional :=
  Proofs.indexed_not_functional G hG F hf

omit [DecidableEq A] [Infinite A] [Nominal A V] in
/-- Exact ownership projects a unique heap even when old messages differ. -/
theorem sc_unique {p : Store A V} {l : A} {σ κ : A → Option V}
    (hp : SC p l σ) (hq : SC p l κ) : σ = κ :=
  Proofs.sc_unique hp hq

/-- With exact ownership, family membership sees only the current heap. -/
theorem lock_observes_heap {Srt : Type} {El : Srt → Type} [∀ i, Nominal A (El i)]
    (I : HInv A V) (s : Srt) (e a : El s) {l : A} {p : WStore A V} {σ : A → Option V}
    (hp : p ∈ scA l σ) : p ∈ (viewLock I l s e).sat a ↔ a = e ∧ I.pred σ :=
  Proofs.lock_observes_heap I s e a hp

/-- Two realizations of the same heap disagree on the history protocol
requiring every payload to be one. No viewLock can distinguish them. -/
theorem indistinguishable {l x : A} (hl : l ≠ x) :
    let σ := (Heap.single x (.num 1)).val
    let P := SeparationComparison.History.Shared x (fun v : Val A => v = .num 1)
    ∃ p q : WStore A (Val A), p ∈ scA l σ ∧ q ∈ scA l σ ∧ p ∈ P ∧ q ∉ P :=
  Proofs.indistinguishable hl

end SSA.RALockTranslation
