module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.SSA.FairPools.Ageing.Thms
import Silmaril.Proofs.SSA.FairPools.Spin.Labels
import Silmaril.Proofs.SSA.FairPools.Spin.Fork

/-! The same closed fork/lock program on blocking and spinning locks. -/

public section
namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root : A}

theorem physical_age {p : Trace root X} (h : p.fair .strong) : p.aged := by
  classical
  apply Strong.ageing
  · intro i hi
    apply h i
    intro k
    obtain ⟨j,hj,he⟩ := hi k
    exact ⟨j,hj,(Finset.mem_filter.mp he).2⟩
  · exact fun _ => Finset.filter_subset _ _
  · intro k
    have he : Eligible root (p.state k) (p.pick k) := by
      have ht := p.tick k
      cases hm : p.miss k with
      | none => rw [hm] at ht; exact .inl ⟨_,_,ht⟩
      | some pair => rw [hm] at ht; exact .inr ⟨_,_,ht.2.2⟩
    exact Finset.mem_filter.mpr ⟨St.mem_threads.mpr (has_tree he),he⟩

variable {W : Type} [NomSepAlg A W] (M : Machine A (RAModelBridge.Sig A) W) (w : W)
  {ℓ a : A} {s : Scheduler A PUnit}

private structure Table (ℓ a : A) (free : Bool) (s : Scheduler A PUnit) : Prop where
  owner : s.tree Thr.main = some (if free then again ℓ else contender ℓ)
  child : s.tree (Sum.inl a) = some (Tree.op (acq ℓ))
  threads : s.thr.dom = {a}
  lock : s.lk.val ℓ = some (if free then .free else .held)

private theorem setup :
    ∃ ℓ a s, ℓ ≠ a ∧ M.PoolReaches (St.init (race (A := A))) w s w ∧ Table ℓ a false s := by
  let c := St.init (race (A := A))
  obtain ⟨ℓ,hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) c ∪ supp w)
  simp only [Finset.mem_union,not_or] at hl
  let d := (c.setTree Thr.main (beginAt ℓ)).setLock ℓ .free
  have hd : M.PoolStep c w {ℓ} d w := .newlock (St.tree_init_main closed) hl.1 hl.2
  have td : d.tree Thr.main = some (beginAt ℓ) := St.tree_setTree_self (St.main_mem_threads c) (support_begin ℓ)
  let e := (d.setTree Thr.main (splitAt ℓ)).setLock ℓ .held
  have he : M.PoolStep d w ∅ e w := .acquire td (FMap.val_insert_self _ _ _)
  have te : e.tree Thr.main = some (splitAt ℓ) := St.tree_setTree_self (St.main_mem_threads d) (support_split ℓ)
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (insert ℓ (supp (𝔸 := A) e ∪ supp w))
  simp only [Finset.mem_insert, Finset.mem_union,not_or] at ha
  let v := e.setTree Thr.main (contender ℓ)
  let s := v.addThr a (Tree.op (acq ℓ))
  have hs : M.PoolStep e w {a} s w := .fork te ha.2.1 ha.2.2
  exact ⟨ℓ,a,s,Ne.symm ha.1,.step hd (.step he (.step hs (.refl _ _))),
    St.tree_setTree_self (St.main_mem_threads e) (support_loop ℓ),
    St.tree_addThr_self v a ⟨_, Tree.supports_op (supp_supports (acq ℓ))⟩,
    rfl,FMap.val_insert_self _ _ _⟩

private theorem alternate {b} (h : Table ℓ a b s) :
    ∃ d, Round M (s,w) Thr.main ∅ (d,w) ∧ Table ℓ a (!b) d := by
  cases b
  · have ht : s.tree Thr.main = some (Tree.node (rel ℓ) fun _ => again ℓ) := by
      rw [← roll]; exact h.owner
    let d := (s.setTree Thr.main (again ℓ)).setLock ℓ .free
    have he : s.Enabled Thr.main := ⟨_,ht,St.enabledT_release _ _ _⟩
    refine ⟨d,⟨St.mem_enabled.mpr he,Finset.disjoint_empty_left _,?_⟩,
      St.tree_setTree_self (St.main_mem_threads s) (support_again ℓ),h.child,h.threads,FMap.val_insert_self _ _ _⟩
    dsimp only
    rw [turn_of_pos ht (stepNode_release _ _ _ _) h.lock]
    exact .ret _ _
  · have ht : s.tree Thr.main = some (Tree.node (acq ℓ) fun _ => contender ℓ) := h.owner
    let d := (s.setTree Thr.main (contender ℓ)).setLock ℓ .held
    have he : s.Enabled Thr.main := ⟨_,ht,St.enabledT_acquire_iff.mpr (by rw [h.lock]; simp)⟩
    refine ⟨d,⟨St.mem_enabled.mpr he,Finset.disjoint_empty_left _,?_⟩,
      St.tree_setTree_self (St.main_mem_threads s) (support_loop ℓ),h.child,h.threads,FMap.val_insert_self _ _ _⟩
    dsimp only
    rw [turn_of_pos ht (stepNode_acquire _ _ _ _) h.lock]
    exact .ret _ _

private def free (k : ℕ) := decide (k % 2 = 1)

private theorem tables (h : Table ℓ a false s) :
    ∃ p : ℕ → Scheduler A PUnit × W, Path M (s,w) p (fun _ => Thr.main) ∧
      ∀ k, Table ℓ a (free k) (p k).1 := by
  have flip (k : ℕ) : free (k+1) = !free k := by
    cases e : free k <;> simp [free] at e ⊢ <;> omega
  let T k := {d // Table ℓ a (free k) d}
  have go (k : ℕ) (x : T k) : ∃ y : T (k+1), Round M (x.1,w) Thr.main ∅ (y.1,w) := by
    obtain ⟨d,hd,he⟩ := alternate M w x.2
    exact ⟨⟨d,by rwa [flip]⟩,hd⟩
  let t : ∀ k, T k := Nat.rec ⟨s,h⟩ fun k x => (go k x).choose
  let p := fun k => ((t k).1,w)
  have act (k) : Round M (p k) Thr.main ∅ (p (k+1)) := (go k (t k)).choose_spec
  exact ⟨p,⟨rfl,fun k => ⟨_,act k⟩⟩,fun k => (t k).2⟩

theorem fork_blocking :
    ∃ (ℓ a : A) (s : Scheduler A PUnit) (p : ℕ → Scheduler A PUnit × W),
      ℓ ≠ a ∧ M.PoolReaches (St.init race) w s w ∧
      Path M (s,w) p (fun _ => Thr.main) ∧ Scheduled .weak (fun k => (p k).1.enabled) (fun _ => Thr.main) ∧
      (∀ k, (p k).1.tree (Sum.inl a) = some (Tree.op
        (⟨.inr .acquire, ℓ⟩ : (thrSig A (RAModelBridge.Sig A)).Act))) ∧
      Often (fun k => Sum.inl a ∈ (p k).1.enabled) := by
  obtain ⟨ℓ,a,s,ne,hr,h⟩ := setup M w
  obtain ⟨p,act,t⟩ := tables M w h
  have child (k) : Sum.inl a ∈ (p k).1.enabled ↔ k % 2 = 1 := by
    have hx := (t k).child
    have hl := (t k).lock
    rw [St.mem_enabled]
    constructor
    · rintro ⟨u,hu,he⟩
      obtain rfl := Option.some.inj (hu.symm.trans hx)
      have hn := St.enabledT_acquire_iff.mp he
      simp [hl,free] at hn
      exact hn
    · intro he
      exact ⟨_,hx,St.enabledT_acquire_iff.mpr (by simp [hl,free,he])⟩
  refine ⟨ℓ,a,s,p,ne,hr,act,scheduled_iff.mpr ⟨fun k => (act.2 k).choose_spec.1,?_⟩,
    fun k => (t k).child,fun k => ⟨2*k+1,by omega,(child _).mpr (by omega)⟩⟩
  intro i n hi
  cases i with
  | inr x => exact ⟨n,le_rfl,rfl⟩
  | inl b =>
    obtain ⟨_,hx,_⟩ := St.mem_enabled.mp (hi n le_rfl)
    have hb := St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_,hx⟩)
    change b ∈ (p n).1.thr.dom at hb
    rw [(t n).threads,Finset.mem_singleton] at hb
    subst b
    have := (child (2*n)).mp (hi (2*n) (by omega))
    omega

end
end SSA.FairPools.Spin.Proofs
