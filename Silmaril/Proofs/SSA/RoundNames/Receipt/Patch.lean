module

public import Silmaril.SSA.RoundNames.Receipt.Defs
import Silmaril.SSA.RoundNames.Repair.Thms

namespace SSA.Pool.RoundNames.Receipt.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

private theorem cell_formula (h : Patch sem w keys T U) (a : A) :
    (U.lk.val a).map (fun e => LCell.full e.2.isHeld e.1) =
      (T.lk.val a).map (fun e => LCell.full e.2.isHeld e.1) := by
  rcases h.locks a with eq | ⟨_, _, _, h₁, h₂, _⟩
  · rw [eq]
  · rw [h₁, h₂]; rfl

private theorem handle_formula (h : Patch sem w keys T U) (a : A) :
    (U.th.val a).map (fun e => (⟨e.1⟩ : Excl F)) =
      (T.th.val a).map (fun e => (⟨e.1⟩ : Excl F)) := by
  rcases h.threads a with eq | ⟨_, _, _, h₁, h₂, _⟩
  · rw [eq]
  · rw [h₁, h₂]; rfl

private theorem agree (h : Patch sem w keys T U) (old : T.Agree z)
    {z' : Part A (Heap A) F} (layout : SameLayout z z') : U.Agree z' := by
  constructor
  · intro a; rw [layout.2, handle_formula h a, old.hdls]
  · intro a; rw [layout.2, cell_formula h a, old.cells]
  · intro a Q here
    rw [layout.2]
    rcases h.threads a with eq | ⟨_, _, _, _, bad, _⟩
    · exact old.runs a Q (eq ▸ here)
    · rw [bad] at here; cases here
  · intro a Q p here
    rw [layout.2]
    rcases h.threads a with eq | ⟨_, _, _, hit, _⟩
    · exact old.stopped a Q p (eq ▸ here)
    · exact old.stopped _ _ _ hit

private theorem good (h : Patch sem w keys T U) (old : T.Good sem) : U.Good sem := by
  constructor
  · intro a Q p here
    rcases h.locks a with eq | ⟨_, _, _, _, now, _, _, _, ok⟩
    · exact old.free a Q p (eq ▸ here)
    · rw [now] at here; cases here; exact ok
  · intro a Q p here
    rcases h.threads a with eq | ⟨_, _, _, _, now, _, _, _, ok⟩
    · exact old.stopped a Q p (eq ▸ here)
    · rw [now] at here; cases here; exact ok
  · intro a e here
    rcases h.locks a with eq | ⟨_, _, _, hit, now, _⟩
    · exact old.precise a e (eq ▸ here)
    · have pr := old.precise a _ hit
      rw [now] at here; cases here; exact pr

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem patch_slots (h : Patch sem w keys σ.toTbl U) : (σ.withTbl U).slots = σ.slots := by
  have lk : U.lk.dom = σ.lk.dom := by
    ext a
    rw [FMap.hdom, FMap.hdom]
    rcases h.locks a with eq | ⟨_, _, _, hit, now, _⟩
    · rw [eq]
    · rw [hit, now]; simp
  have th : U.th.dom = σ.th.dom := by
    ext a
    rw [FMap.hdom, FMap.hdom]
    rcases h.threads a with eq | ⟨_, _, _, hit, now, _⟩
    · rw [eq]
    · rw [hit, now]; simp
  simp only [Cfg.slots, Cfg.withTbl, lk, th]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem patch_layout (h : Patch sem w keys σ.toTbl U) (frame : SameLayout g g') (i : Slot A) :
    SameLayout (σ.part g i) ((σ.withTbl U).part g' i) := by
  cases i with
  | env => exact frame
  | lock a =>
    rcases h.locks a with eq | ⟨_, _, _, hit, now, _, _, same, _⟩
    · simp only [Cfg.part, Cfg.withTbl, eq]; exact ⟨rfl, rfl⟩
    · simp only [Cfg.part, Cfg.withTbl, hit, now]; exact same
  | ent a =>
    rcases h.threads a with eq | ⟨_, _, _, hit, now, _, _, same, _⟩
    · simp only [Cfg.part, Cfg.withTbl, eq]; exact ⟨rfl, rfl⟩
    · simp only [Cfg.part, Cfg.withTbl, hit, now]; exact same
  | _ => exact ⟨rfl, rfl⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem patch_fits (h : Patch sem w keys σ.toTbl U) (frame : SameLayout g g')
    (fit : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (σ.withTbl U) g' z' ∧ SameLayout z z' := by
  obtain ⟨z', hp, layout⟩ := product_layout (fun i _ => patch_layout h frame i) fit.prod
  refine ⟨z', ⟨?_, agree h fit.agree layout, good h fit.good, fit.out⟩, layout⟩
  rwa [patch_slots h]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem exposed_access (h : Patch sem w keys T σ.toTbl) (frame : SameLayout g g')
    (hit : Exposed keys w T g) (fit : Fits sem σ g') : Access sem w σ.toTbl g' := by
  rcases hit with ⟨a, Q, p, old, off, has, mem⟩ | ⟨a, Q, p, old, off, has, mem⟩
  · rcases h.locks a with eq | ⟨_, _, _, _, _, key, _⟩
    · obtain ⟨_, take⟩ := can_acquire fit (eq.trans old) (by rw [frame.2]; exact has)
      exact .hit .lock take mem
    · exact (off key).elim
  · rcases h.threads a with eq | ⟨_, _, _, _, _, key, _⟩
    · obtain ⟨_, take⟩ := can_join fit (eq.trans old) (by rw [frame.2]; exact has)
      exact .hit .thread take mem
    · exact (off key).elim

end SSA.Pool.RoundNames.Receipt.Proofs
