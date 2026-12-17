module

public import Silmaril.SSA.RoundNames.Receipt.Defs
import Silmaril.SSA.RoundNames.Repair.Thms
import Silmaril.Proofs.SSA.RoundNames.Receipt.Patch
import Silmaril.Proofs.SSA.RoundNames.Receipt.Actions

namespace SSA.Pool.RoundNames.Receipt.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] {S : ActSig} [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S (Heap A)} {sem : F → Set (Part A (Heap A) F)}
  {E : Env A (Heap A) F X}

variable {w : A} {keys : Set (Slot A)} {T U : Tbl A (Heap A) F}
  {σ : Cfg A S (Heap A) F X} {g g' z : Part A (Heap A) F}

variable {D : Finset A} {t : A} {B N : Finset A} {τ : Cfg A S (Heap A) F X}

public theorem heap_known [MulAction (FinPerm A) E.Q] {q : E.Q}
    (known : Known E D σ q) (fit : FitsAt sem σ (E.part q) z) : supp z.1 ⊆ D := by
  have frame := known.env.supp_part (Finset.Subset.refl _) known.state
  have h := supports_iff_supp.mp (Cfg.supports_prod known.pool (supports_iff_supp.mpr frame) fit.prod)
  rw [supp_prod] at h
  exact Finset.subset_union_left.trans h

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem plainStep {c c' p p' l T'}
    (hit : σ.pool.val t = some (c, p)) (node : NodeOf c l B N c')
    (act : TAct sem σ.toTbl p l T' p') : Step M sem σ g t B N ((σ.withTbl T').setThr t c' p') := by
  cases node with
  | join => exact .join hit act
  | detach => exact .detach hit act
  | newlock => exact .newlock hit act
  | acquire => exact .acquire hit act
  | release => exact .release hit act
  | destroy => exact .destroy hit act

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem plain {c c' p p' l T'}
    (hit : σ.pool.val t = some (c, p)) (node : NodeOf c l B N c')
    (act : TAct sem σ.toTbl p l T' p') (h : Patch sem w keys σ.toTbl U)
    (miss : ¬ (Turn.mk σ t B N ((σ.withTbl T').setThr t c' p')).took sem w) :
    ∃ U' N', Step M sem (σ.withTbl U) g' t B N' (((σ.withTbl T').setThr t c' p').withTbl U') ∧
      D ∪ N' = D ∪ N ∧ Patch sem w keys T' U' := by
  have off : w ∉ l.given := fun hw => miss ⟨_, _, _, _, _, _, hit, node, act, rfl, hw⟩
  obtain ⟨U', act', same⟩ := action h act off
  exact ⟨U', N, plainStep (σ := σ.withTbl U) hit node act', rfl, same⟩

private theorem carry {h e v e' v' r y : Heap A} {a : S.Act} {b : S.Ret a.kind}
    (pers : M.PersAct a) (safe : M.step a h ≠ none) (arg : supp a ⊆ D)
    (old : Join h e v) (act : M.ActStep a v B b y) (after : Join r e y)
    (now : Join h e' v') (layout : e'.dom = e.dom)
    (oldKnown : supp v ⊆ D) (known : supp v' ⊆ D) (dis : Disjoint B D) :
    ∃ y', M.ActStep a v' B b y' ∧ Join r e' y' ∧
      D ∪ (supp v' ∪ supp (b, y')) = D ∪ (supp v ∪ supp (b, y)) := by
  have j : Join r e' (r.union e') := ⟨by rw [layout]; exact after.1, rfl⟩
  have he : supp e ⊆ D := by
    rw [Heap.w1 _ _ _ old] at oldKnown
    exact Finset.subset_union_right.trans oldKnown
  have he' : supp e' ⊆ D := by
    rw [Heap.w1 _ _ _ now] at known
    exact Finset.subset_union_right.trans known
  obtain ⟨_, ok, has, sub, fresh⟩ := act
  obtain ⟨O, ok', has'⟩ := pers.move safe old ok has sub (dis.mono_right arg) fresh
    after now j (dis.mono_right he')
  have eq : D ∪ (supp v' ∪ supp (b, r.union e')) = D ∪ (supp v ∪ supp (b, y)) := by
    rw [supp_prod, supp_prod, Heap.w1 _ _ _ after, Heap.w1 _ _ _ j]
    ext x
    simp only [Finset.mem_union]
    grind
  refine ⟨_, ⟨O, ok', has', ?_, dis.mono_right known⟩, j, eq⟩
  intro x hx
  have before : x ∈ D ∪ (supp v ∪ supp (b, y)) := Finset.mem_union_right _ (Finset.mem_union_right _ (sub hx))
  rw [← eq] at before
  have out := Finset.disjoint_left.mp dis hx
  exact ((Finset.mem_union.mp ((Finset.mem_union.mp before).resolve_left out)).resolve_left (fun hv => out (known hv)))

/-- Preserve the actual thread, allocated names and private update.
The scheduler's union stays equal even if its internal learnt set changes. -/
public theorem step (pers : ∀ a, M.PersAct a) (h : Patch sem w keys σ.toTbl U)
    (frame : SameLayout g g') {z'} (fit : FitsAt sem σ g z) (fit' : FitsAt sem (σ.withTbl U) g' z')
    (layout : SameLayout z z') (bound : Supports (↑D : Set A) σ)
    (oldHeap : supp z.1 ⊆ D) (newHeap : supp z'.1 ⊆ D) (safe : ¬ LFault M sem D σ)
    (act : Step M sem σ g t B N τ) (dis : Disjoint B D) (miss : ¬ (Turn.mk σ t B N τ).took sem w) :
    ∃ U' N', Step M sem (σ.withTbl U) g' t B N' (τ.withTbl U') ∧
      D ∪ N' = D ∪ N ∧ Patch sem w keys τ.toTbl U' := by
  cases act with
  | @base k v κ p e y _ b u r hit rest prod run sub =>
    have nf := not_thrFault_step (fun hf => safe ⟨_, _, _, hit, hf⟩)
    have av : supp (⟨k, v⟩ : S.Act) ⊆ D := by
      rw [ActSig.supp_act]
      exact supports_iff_supp.mp
        (Tree.supports_node_arg (S := thrSigF A F S) (k := .inl k) (Cfg.supports_thr bound hit).2.1)
    have atT := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hit)
    obtain ⟨f, whole, j⟩ := fit.prod.take atT
    rw [Cfg.part_thr_of hit, whole.func rest] at j
    have eq := join_func prod j
    subst y
    obtain ⟨e', rest', same⟩ := product_layout (fun i _ => patch_layout h frame i) rest
    rw [← patch_slots h] at rest' atT
    have hit' : (σ.withTbl U).pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) := hit
    obtain ⟨f', whole', j'⟩ := fit'.prod.take atT
    rw [Cfg.part_thr_of hit', whole'.func rest'] at j'
    obtain ⟨_, run', sub', learned⟩ := carry (pers ⟨k, v⟩) nf av prod.1 run sub j'.1 same.1
      oldHeap newHeap dis
    exact ⟨U, _, .base hit' rest' j' run' sub', learned, h⟩
  | fork hit prec ok j ids outs act prod absent =>
    obtain ⟨U₂, next, same⟩ := action h act (by simp [Lbl.given])
    rw [prod.func fit.prod, ← layout.2] at absent
    exact ⟨U₂, _, .fork (T' := U₂) hit prec ok j ids outs next fit'.prod absent, rfl, same⟩
  | stop hit tok run ok =>
    exact ⟨_, _, .stop hit tok (thread h run (by simp)) ok, rfl, thIns h _ _⟩
  | stopRest hit tok ok absent j =>
    exact ⟨U, _, .stopRest hit tok ok (thread h absent (by simp)) j, rfl, h⟩
  | ret hit => exact ⟨U, _, .ret hit, rfl, h⟩
  | join hit act => exact plain hit .join act h miss
  | detach hit act => exact plain hit .detach act h miss
  | newlock hit act => exact plain hit .newlock act h miss
  | acquire hit act => exact plain hit .acquire act h miss
  | release hit act => exact plain hit .release act h miss
  | destroy hit act => exact plain hit .destroy act h miss

end SSA.Pool.RoundNames.Receipt.Proofs
