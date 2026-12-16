module

public import Silmaril.SSA.SeparationInstitution.Native.Machine
public import Silmaril.SSA.Krishnaswami.Model.RALock.Thms

/-!
# Contracts in Neel Krishnaswami's view-cell machine

Here the *resource* is a well-formed store. Joining two stores checks
cross-part compatibility of histories and views. The lock machine adds
the free-lock component. The upstream proofs are in `Model/RAModel`
and `Model/RALock`.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Views

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RA
open scoped Pointwise

variable {A V : Type} [DecidableEq A] [Nominal A V] [Infinite A]
  {τ l : A} {σ₁ σ₂ : A → Option V}

theorem sync :
    Native.Runs (raW A V) .part (Tree.op (⟨RKind.join, (l, τ)⟩ : (raSig A V).Act))
      ((Native.resource (WStore A V)).sep (scA τ σ₁) (scA l σ₂))
      {q | q.2 ∈ scA l (hunion σ₁ σ₂)} := by
  rw [Native.sep_star]
  exact (Native.runs_iff ..).mpr raW_triple_sync

theorem unsync (h : ∀ y, σ₁ y = none ∨ σ₂ y = none) :
    Native.Runs (raW A V) .part (Tree.op (⟨RKind.fork, l⟩ : (raSig A V).Act))
      (scA l (hunion σ₁ σ₂)) {q | q.2 ∈ (Native.resource (WStore A V)).sep (scA q.1 σ₁) (scA l σ₂)} := by
  simp only [Native.sep_star]
  exact (Native.runs_iff ..).mpr (raW_triple_unsync h)

variable {Srt : Type} {El : Srt → Type} [∀ s, Nominal A (El s)]

/-- The body runs on the union of the thread heap and a heap supplied
by the lock. It must restore a disjoint heap satisfying the invariant. -/
theorem with_lock {X : Type} [Nominal A X] (I : HInv A V) (s : Srt) (e : El s)
    {body : Tree (raLockSig A V El).R X} {Q : Set (X × WStore A V)}
    {R : X → (A → Option V) → Prop} {sb sQ sR : Finset A}
    (hb : Supports (↑sb : Set A) body) (hQ : Supports (↑sQ : Set A) Q)
    (hR : ∀ π : FinPerm A, (∀ a ∈ sR, π a = a) → ∀ x σ, R x σ → R (π • x) (pm π σ))
    (hr : ∀ σ, I.pred σ → Native.Runs (raLockM A V El) .part body (scA l (hunion σ₁ σ)) Q)
    (hp : ∀ x h, (x, h) ∈ Q → ∃ σ σ', I.pred σ' ∧ (∀ y, σ y = none ∨ σ' y = none) ∧
      h ∈ scA l (hunion σ σ') ∧ R x σ) :
    Native.Runs (raLockM A V El) .part (withLock (viewLock I l s e) l τ body) (scA τ σ₁)
      {q | ∃ σ, R q.1.1 σ ∧ q.2 ∈ scA q.1.2 σ} :=
  (Native.runs_iff ..).mpr (raLock_triple_withLock I s e hb hQ hR
    (fun σ hσ => (Native.runs_iff ..).mp (hr σ hσ)) hp)

theorem write_read (s : Srt) (e : El s) {x : A} (v : V) {s₁ : Finset A}
    (hs : FunSupports (↑s₁ : Set A) σ₁) (hx : σ₁ x = none) :
    Native.Runs (raLockM A V El) .part
      (withLock (viewLock (cellInv x) l s e) l τ
        (Tree.bind (memOp El (⟨RKind.write, (l, x, v)⟩ : (raSig A V).Act)) fun _ =>
          memOp El (⟨RKind.read, (l, x)⟩ : (raSig A V).Act)))
      (scA τ σ₁) {q | ∃ σ', (q.1.1 = v ∧ σ' = σ₁) ∧ q.2 ∈ scA q.1.2 σ'} :=
  (Native.runs_iff ..).mpr (raLock_write_read s e v hs hx)

variable {ι X : Type} [Nominal A X] [DecidableEq ι] (I : ι → HInv A V) (keys : ι → A)
  (s : ι → Srt) (e : ∀ i, El (s i))
  (inj : Function.Injective fun i =>
    (⟨s i, viewLock (I i) (keys i) (s i) (e i)⟩ : Σ s, Fam A (El s) (WStore A V)))

/-- Convert a thread contract to safety with the changing bank of
free locks. Compose the results with `Native.Shares.inter`. -/
theorem share {c : Tree (raLockSig A V El).R X} {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (ha : Machine.Acts (Machine.TAct El (raW A V)) c) (hr : Native.Runs (raLockM A V El) .part c P Q)
    {D sQ : Finset A} (hQ : Supports (↑sQ : Set A) Q) (hc : Supports (↑D : Set A) c) (hd : sQ ⊆ D) :
    Native.Shares (Machine.lockMachine (raLocks I keys s e inj)) (Machine.LockInv (raLocks I keys s e inj))
      D c {w | w.1 ∈ P ∧ w.2 = Free.none} (fun _ => Machine.upPost ι Q) := by
  apply (Native.shares_iff ..).mpr
  rintro ⟨w, _⟩ ⟨hp, rfl⟩
  exact raLock_safe I keys s e inj ha ((Native.runs_iff ..).mp hr) hQ hc hd hp

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Views
