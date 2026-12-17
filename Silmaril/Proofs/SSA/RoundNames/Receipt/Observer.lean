module

public import Silmaril.SSA.RoundNames.Receipt.Defs
import Silmaril.Proofs.SSA.RoundNames.Receipt.Actions
import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

namespace SSA.Pool.RoundNames.Receipt.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

variable {H : Env A (Heap A) F X} {f : E.Q → H.Q} {e : Event E}
  {a : A} {Q : F} {p p' r r' : Part A (Heap A) F}

private theorem free_patch (h : Patch sem w keys T U) (site : Slot.lock a ∈ keys)
    (hit : w ∈ supp p) (shape : SameLayout p p') (ok : p' ∈ sem Q) :
    Patch sem w keys (T.lkIns a (Q, .free p)) (U.lkIns a (Q, .free p')) := by
  refine ⟨fun b => ?_, h.threads⟩
  by_cases eq : b = a
  · subst b
    exact .inr ⟨Q, p, p', FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _, site, hit, shape, ok⟩
  · simpa [Tbl.lkIns, eq] using h.locks b

private theorem stop_patch (h : Patch sem w keys T U) (site : Slot.ent a ∈ keys)
    (hit : w ∈ supp p) (shape : SameLayout p p') (ok : p' ∈ sem Q) :
    Patch sem w keys (T.thIns a (Q, .stopped p)) (U.thIns a (Q, .stopped p')) := by
  refine ⟨h.locks, fun b => ?_⟩
  by_cases eq : b = a
  · subst b
    exact .inr ⟨Q, p, p', FMap.val_insert_self _ _ _, FMap.val_insert_self _ _ _, site, hit, shape, ok⟩
  · simpa [Tbl.thIns, eq] using h.threads b

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem quiet (label : e.label = .quiet) (alt : Alternate H f e .quiet) :
    Outside sem w keys S H f e := by
  intro σ τ U N h rd mv
  rw [label] at mv
  obtain ⟨rfl, eq⟩ := mv.quiet_inv
  exact ⟨_, _, alt.accept N rd, .quiet (alt.dst.2.trans (eq.trans alt.src.2.symm)), h, alt.dst,
    Finset.notMem_empty _⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem newlock (label : e.label = .node (.newlock a Q p))
    (alt : Alternate H f e (.node (.newlock a Q p'))) (site : Slot.lock a ∈ keys)
    (hit : w ∈ supp p) (off : w ∉ supp p') (shape : SameLayout p p') (ok : p' ∈ sem Q)
    (split : Join p' r (H.part (f e.src))) (add : Join r (cell (Heap A) a (LCell.full false Q)) (H.part (f e.dst))) :
    Outside sem w keys S H f e := by
  intro σ τ U N h rd mv
  rw [label] at mv
  obtain ⟨_, act, _, rfl⟩ := mv.node_inv
  cases act with
  | node _ old =>
    obtain ⟨_, prec, absent, _, _, _, rfl⟩ := old.newlock_inv
    have here : U.lk.val a = none := by
      rcases h.locks a with eq | ⟨_, _, _, bad, _⟩
      · exact eq.trans absent
      · rw [absent] at bad; cases bad
    have next := TAct.newlock (sem := sem) a Q p' prec here ok split add
    exact ⟨_, _, alt.accept N rd, .node (.node trivial next) (Finset.disjoint_empty_left _),
      free_patch h site hit shape ok, alt.dst, off⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem release {cl : LCell F} (label : e.label = .node (.release a p))
    (alt : Alternate H f e (.node (.release a p'))) (site : Slot.lock a ∈ keys)
    (hit : w ∈ supp p) (off : w ∉ supp p') (shape : SameLayout p p') (ok : p' ∈ sem cl.fml)
    (held : cl.held = true) (cellPart : Join r (cell (Heap A) a cl) (H.part (f e.src)))
    (split : Join p' r' r) (add : Join r' (cell (Heap A) a (cl.setHeld false)) (H.part (f e.dst))) :
    Outside sem w keys S H f e := by
  intro σ τ U N h rd mv
  rw [label] at mv
  obtain ⟨_, act, _, rfl⟩ := mv.node_inv
  cases act with
  | node _ old =>
    obtain ⟨c, _, _, _, j, locked, _, _, _, rfl⟩ := old.release_inv
    obtain ⟨_, here, _⟩ := cell_sub (Sub.of_join_right j)
    have same : c.fml = cl.fml :=
      (cell_sub_fml (Sub.of_join_right j) here).1.symm.trans
        (cell_sub_fml (Sub.of_join_right cellPart) (by rw [alt.src.2]; exact here)).1
    rw [same] at locked ⊢
    have still : U.lk.val a = some (cl.fml, .held) := by
      rcases h.locks a with eq | ⟨_, _, _, bad, _⟩
      · exact eq.trans locked
      · rw [locked] at bad; cases bad
    have next := TAct.release (sem := sem) a cl p' held cellPart still ok split add
    exact ⟨_, _, alt.accept N rd, .node (.node trivial next) (Finset.disjoint_empty_left _),
      free_patch h site hit shape ok, alt.dst, off⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
public theorem stop (label : e.label = .node (.stop a p)) (alt : Alternate H f e (.node (.stop a p')))
    (site : Slot.ent a ∈ keys) (hit : w ∈ supp p) (off : w ∉ supp p') (shape : SameLayout p p')
    (ok : p' ∈ sem Q) (tok : Join r (runTok (Heap A) a Q) (H.part (f e.src)))
    (split : Join p' (H.part (f e.dst)) r)
    (gone : Join (E.part e.dst) (runTok (Heap A) a Q) (E.part e.src) →
      Join (H.part (f e.dst)) (runTok (Heap A) a Q) (H.part (f e.src))) :
    Outside sem w keys S H f e := by
  intro σ τ U N h rd mv
  have formula (R : F) (u : Part A (Heap A) F) (j : Join u (runTok (Heap A) a R) (E.part e.src)) : R = Q := by
    have old := runTok_sub (Sub.of_join_right j)
    have new := runTok_sub (Sub.of_join_right tok)
    rw [alt.src.2, old] at new
    cases new; rfl
  rw [label] at mv
  obtain ⟨_, act, _, rfl⟩ := mv.node_inv
  cases act with
  | stop a R _ j run act =>
    obtain rfl := formula _ _ j
    obtain ⟨_, run', _, _, rfl⟩ := act.stop_inv
    rw [run] at run'; cases run'
    have here := thread h run (by simp)
    have next := EAct.stop (sem := sem) a _ p' tok here (.stop a _ p' here ok split)
    exact ⟨_, _, alt.accept N rd, .node next (Finset.disjoint_empty_left _),
      stop_patch h site hit shape ok, alt.dst, off⟩
  | gone a R _ j absent _ =>
    obtain rfl := formula _ _ j
    have next := EAct.gone (sem := sem) a _ p' (gone j) (thread h absent (by simp)) ok
    exact ⟨_, _, alt.accept N rd, .node next (Finset.disjoint_empty_left _), h, alt.dst, off⟩
  | node plain _ => cases plain

end SSA.Pool.RoundNames.Receipt.Proofs
