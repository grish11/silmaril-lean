module

public import Silmaril.SSA.RAMovingFrame.Defs
import Silmaril.Proofs.SSA.RAMovingFrame.Read

public section

namespace Silmaril.Proofs.SSA.RAMovingFrame

open _root_.SSA Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {τ x : A} {v b : V} {c d : Tree (raSig A V).R X} {h k l : WStore A V} {B : Finset A}

variable {U : View A} {y : A}

/-- Exactly when a fresh allocation preserves downward-pointing views.
Every prior view at the new key is zero, where the allocator publishes U. -/
theorem downward_alloc_iff (down : Downward h.val) (key : h.val.val τ = some (.view U))
    (fresh : y ∉ supp h.val) (v : V) :
    Downward (h.val.put y (some (.hist (Hist.empty.add 0 (v, U))))) ↔
      ∀ a c M, h.val.val a = some c → c.HasView M → ∀ x, U.ts x ≤ M.ts x := by
  let H := Hist.empty.add 0 (v, U)
  have new : (h.val.put y (some (.hist H))).val y = some (.hist H) := Store.put_val_self ..
  constructor
  · intro d a c M e hv
    have ne : a ≠ y := fun eq => fresh (eq ▸ Store.mem_supp_of_val e)
    have old : (h.val.put y (some (.hist H))).val a = some c := by
      rw [Store.put_val_ne _ _ ne, e]
    have msg : H.msg (M.ts y) = some (v, U) := by rw [hasView_ts_zero e hv fresh]; rfl
    exact d a c M old hv y H v U new msg
  · intro dominates a c M ac hv z K val T zk msg
    have old : ∃ i d, h.val.val i = some d ∧ d.HasView M := by
      by_cases eq : a = y
      · subst a
        rw [Store.put_val_self] at ac
        cases ac
        obtain ⟨t, b, hit⟩ := hv
        by_cases zero : t = 0
        · subst t
          cases hit
          exact ⟨τ, _, key, rfl⟩
        simp [Hist.add_msg, zero, Hist.empty] at hit
      exact ⟨a, c, by rwa [Store.put_val_ne _ _ eq] at ac, hv⟩
    obtain ⟨i, d, old, points⟩ := old
    by_cases eq : z = y
    · subst z
      rw [Store.put_val_self] at zk
      cases zk
      rw [hasView_ts_zero old points fresh, Hist.add_msg_self] at msg
      cases msg
      exact dominates i d _ old points
    rw [Store.put_val_ne _ _ eq] at zk
    exact down i d M old points z K val T zk msg

private theorem allocates (key : h.val.val τ = some (.view U)) (v : V) :
    ∃ y k, y ∉ supp h.val ∧
      (raW A V).Step (Tree.op (⟨.alloc, (τ, v)⟩ : (raSig A V).Act)) h {y} (Tree.ret y) k ∧
      k.val = h.val.put y (some (.hist (Hist.empty.add 0 (v, U)))) := by
  let a : (raSig A V).Act := ⟨.alloc, (τ, v)⟩
  obtain ⟨y, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) h.val ∪ supp a)
  have no : y ∉ supp h.val := fun hy => fresh (Finset.mem_union_left _ hy)
  have na : y ∉ supp a := fun hy => fresh (Finset.mem_union_right _ hy)
  let w := h.val.put y (some (.hist (Hist.empty.add 0 (v, U))))
  have st : (raMachine A V).Step (Tree.op a) h.val {y} (Tree.ret y) w := by
    refine step_op_iff.mpr ⟨_, y, newStep_some key rfl,
      ⟨y, no, fun e => na (supp_val_subset_alloc τ v e), rfl⟩, ?_,
      Finset.disjoint_singleton_left.mpr na, Finset.disjoint_singleton_left.mpr no, rfl⟩
    change {y} ⊆ supp (𝔸 := A) (y, w)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  obtain ⟨k, eq, step⟩ := st.sub ra_keeps
  exact ⟨y, k, no, step, eq⟩

omit [Infinite A] in
private theorem twoViews (τ σ x : A) (ht : τ ≠ x) (hs : σ ≠ x) (ne : σ ≠ τ) (v : V) :
    ∃ h : WStore A V, Downward h.val ∧ Stamped h.val ∧ h.val.val τ = some (.view (View.zero.set x 1)) ∧
      h.val.val σ = some (.view View.zero) ∧ ∃ H, h.val.val x = some (.hist H) := by
  let Z : View A := View.zero
  let U := Z.set x 1
  let H := (Hist.empty.add 0 (v, Z)).add 1 (v, U)
  let w := (twoMsg σ x v).put τ (some (.view U))
  have key : w.val τ = some (.view U) := Store.put_val_self ..
  have reader : w.val σ = some (.view Z) := by simp [w, twoMsg, Store.put_val, ne, Z]
  have hist : w.val x = some (.hist H) := by
    simp [w, twoMsg, Store.put_val, ht.symm, hs.symm, H, U, Z]
  have cells (a : A) c (e : w.val a = some c) :
      c = .view U ∨ c = .view Z ∨ (a = x ∧ c = .hist H) := by
    by_cases eq : a = τ
    · subst a; cases key.symm.trans e; exact .inl rfl
    by_cases eq' : a = σ
    · subst a; cases reader.symm.trans e; exact .inr (.inl rfl)
    by_cases eq'' : a = x
    · subst a; cases hist.symm.trans e; exact .inr (.inr ⟨rfl, rfl⟩)
    simp [w, twoMsg, Store.put_val, eq, eq', eq''] at e
  have points (a c M) (e : w.val a = some c) (hv : c.HasView M) (z K)
      (k : w.val z = some (.hist K)) : K.msg (M.ts z) = some (v, M) := by
    rcases cells z _ k with bad | bad | ⟨eq, he⟩
    · cases bad
    · cases bad
    subst z
    cases he
    have choice : M = U ∨ M = Z := by
      rcases cells a c e with rfl | rfl | ⟨_, rfl⟩
      · exact .inl hv
      · exact .inr hv
      obtain ⟨t, b, m⟩ := hv
      rcases t with _ | _ | t
      · cases m; exact .inr rfl
      · cases m; exact .inl rfl
      · simp [H, Hist.add_msg, Hist.empty] at m
    rcases choice with rfl | rfl <;> simp [H, U, Z, View.zero, Hist.add_msg]
  have wf : WF w := by
    intro a c M e hv z K k
    rw [points a c M e hv z K k]; exact Option.some_ne_none _
  have stamp : Stamped w := by
    intro z K t b M kz msg
    rcases cells z _ kz with bad | bad | ⟨eq, he⟩
    · cases bad
    · cases bad
    subst z
    cases he
    rcases t with _ | _ | t
    · cases msg; rfl
    · cases msg; simp [U]
    · simp [H, Hist.add_msg, Hist.empty] at msg
  refine ⟨⟨w, wf⟩, ?_, stamp, key, reader, H, hist⟩
  intro a c M e hv z K b T k m
  cases (points a c M e hv z K k).symm.trans m
  exact fun _ => le_rfl

/-- A successful fresh allocation on the ordinary well-formed machine can
destroy downward closure and invalidate unused-read elimination. -/
theorem allocation_counterexample (τ σ x : A) (ht : τ ≠ x) (hs : σ ≠ x) (ne : σ ≠ τ) (v : V) :
    ∃ (h k : WStore A V) (y : A), Downward h.val ∧ Stamped h.val ∧ (∃ H, h.val.val x = some (.hist H)) ∧
      y ∉ supp h.val ∧ (raW A V).Step (Tree.op (⟨.alloc, (τ, v)⟩ : (raSig A V).Act))
        h {y} (Tree.ret y) k ∧
      ¬ Downward k.val ∧ ¬ LogRefAt false (Tree.ret ()) (ignoreRead σ y (Tree.ret ())) k := by
  obtain ⟨h, down, stamp, key, reader, hx⟩ := twoViews τ σ x ht hs ne v
  obtain ⟨y, k, fresh, step, eq⟩ := allocates key v
  have diff : σ ≠ y := fun e => fresh (e ▸ Store.mem_supp_of_val reader)
  have read : k.val.val σ = some (.view View.zero) := by rw [eq, Store.put_val_ne _ _ diff, reader]
  have hist : k.val.val y = some (.hist (Hist.empty.add 0 (v, View.zero.set x 1))) := by
    rw [eq, Store.put_val_self]
  have notQuiet : ¬ QuietRead k.val σ y := by
    rintro ⟨U, H, t, v', M, a, b, _, m, le⟩
    cases read.symm.trans a
    cases hist.symm.trans b
    cases t with
    | succ t => simp [Hist.add_msg, Hist.empty] at m
    | zero =>
      cases m
      have bad := le x
      simp [View.zero] at bad
  exact ⟨h, k, y, down, stamp, hx, fresh, step, fun after => notQuiet (downward_quiet after read hist),
    fun r => notQuiet ((eliminate_read_iff read hist).mp r)⟩

end Silmaril.Proofs.SSA.RAMovingFrame
