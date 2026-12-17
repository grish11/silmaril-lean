module

public import Silmaril.SSA.RoundNames.Repair.Defs
public import Silmaril.SSA.PoolScripts.History.Defs

/-! Source-thread receipts in Neel Krishnaswami's SC pool.
Original Silmaril definitions for the (NI) argument in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15. -/

@[expose] public section
namespace SSA.Pool.RoundNames.Receipt
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

/-- The private step omitted from the public history. Keep its endpoints
and actor so that two plays of the same script are distinguishable. -/
structure Turn (A : Type) (S : ActSig) (F X : Type) where
  src : Cfg A S (Heap A) F X
  actor : A
  made : Finset A
  learnt : Finset A
  dst : Cfg A S (Heap A) F X

/-- An actual join, acquire or destroy by the displayed thread. Occurrence
in the scheduler's knowledge or in a frame does not qualify. -/
def Turn.took (e : Turn A S F X) (sem : F → Set (Part A (Heap A) F)) (w : A) : Prop :=
  ∃ c p l c' U p', e.src.pool.val e.actor = some (c, p) ∧ NodeOf c l e.made e.learnt c' ∧
    TAct sem e.src.toTbl p l U p' ∧ e.dst = (e.src.withTbl U).setThr e.actor c' p' ∧ w ∈ l.given

/-- The native finite trace with the selected pool's steps retained, including
forked descendants. Each list is in chronological order. -/
inductive Logged (M : Machine A S (Heap A)) (sem : F → Set (Part A (Heap A) F))
    (E : Env A (Heap A) F X) : List (Event E) → List (Turn A S F X) →
    PoolScripts.Whole S E → PoolScripts.Whole S E → Prop where
  | refl (x) : Logged M sem E [] [] x x
  | step {es ts x D σ q t B N τ z} :
      Logged M sem E es ts x (D, σ, q) → FitsAt sem σ (E.part q) z →
      Step M sem σ (E.part q) t B N τ → Disjoint B (D ∪ supp z.1) →
      Logged M sem E es (ts ++ [⟨σ, t, B, N, τ⟩]) x (D ∪ N ∪ supp z.1, τ, q)
  | move {es ts x y v} (e : Event E) :
      Logged M sem E es ts x y →
      EMove sem E.part (fun q B N l q' =>
        E.move q B N l e.mark q' ∧ e = ⟨q, B, l, e.mark, q'⟩) y v →
      Logged M sem E (es ++ [e]) ts x v

/-- Only designated free or stopped payloads containing w may change.
Their keys, formulas, heap addresses and tokens stay fixed. -/
structure Patch (sem : F → Set (Part A (Heap A) F)) (w : A) (keys : Set (Slot A))
    (T U : Tbl A (Heap A) F) : Prop where
  locks : ∀ a, U.lk.val a = T.lk.val a ∨ ∃ Q p p',
    T.lk.val a = some (Q, .free p) ∧ U.lk.val a = some (Q, .free p') ∧
    Slot.lock a ∈ keys ∧ w ∈ supp p ∧ SameLayout p p' ∧ p' ∈ sem Q
  threads : ∀ a, U.th.val a = T.th.val a ∨ ∃ Q p p',
    T.th.val a = some (Q, .stopped p) ∧ U.th.val a = some (Q, .stopped p') ∧
    Slot.ent a ∈ keys ∧ w ∈ supp p ∧ SameLayout p p' ∧ p' ∈ sem Q

/-- A direct outside read of a payload exempt from the edit. In particular
this can be the stopped part or released payload of a selected thread. -/
def Exposed (keys : Set (Slot A)) (w : A) (T : Tbl A (Heap A) F) (g : Part A (Heap A) F) : Prop :=
  (∃ a Q r, T.lk.val a = some (Q, .free r) ∧ Slot.lock a ∉ keys ∧ a ∈ g.2.2.1.dom ∧ w ∈ supp r) ∨
  (∃ a Q r, T.th.val a = some (Q, .stopped r) ∧ Slot.ent a ∉ keys ∧ a ∈ g.2.1.dom ∧ w ∈ supp r)

end SSA.Pool.RoundNames.Receipt
