module

public import Silmaril.SSA.MergeRuns.Valley.Defs

/-!
# Two complete exits across a temporary release

Silmaril proof of Neel Krishnaswami's *ssa-v2*, §7.6 test of `l ↦ 0`.
We use his exact heap and ghost step characterizations. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine SSA.Std
open Silmaril.SSA.SpawnLaws (PoolFault)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {l : 𝔸}
  {D : Finset 𝔸} {e : (model 𝔸).T PUnit}

private theorem atom_take (l : 𝔸) (v : Val 𝔸) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt ((inhalePtT l v).bind fun _ => e) emp e (Heap.single l v) := by
  constructor
  · intro g w w' j j' _
    obtain rfl := join_func j (join_comm (join_emp g))
    have st := (step_inhale_pt_iff (x := PUnit.unit)).mpr ⟨join_comm j', rfl⟩
    exact st.op_bind (fun π hπ _ => se π hπ) (Finset.disjoint_empty_left D)
  · refine ⟨inhaleA .unit (ptF l v), _, rfl, ?_⟩
    intro g w j
    obtain rfl := join_func j (join_comm (join_emp g))
    refine ⟨?_, fun st => ?_⟩
    · intro hf
      have ok := withGhostT_step_inhale (M₀ := mach 𝔸) (ptF l v) w
      exact Option.some_ne_none _ (ok.symm.trans hf)
    · obtain ⟨h, rfl⟩ := step_inhale_pt_iff.mp st
      exact ⟨rfl, rfl, join_comm h⟩

private theorem atom_give {F : Fam 𝔸 ((model 𝔸).ty .unit) (Heap 𝔸)} {h : Heap 𝔸}
    (hd : F.Determinate) (hm : h ∈ F.sat PUnit.unit) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt (((model 𝔸).exhale .unit F).bind fun _ => e) h e emp := by
  constructor
  · intro g w w' j j' _
    obtain rfl := join_func j' (join_comm (join_emp g))
    have st := step_exhale_of (M₀ := mach 𝔸) Heap.w1 hd (join_comm j) hm
    exact st.op_bind (fun π hπ _ => se π hπ) (Finset.disjoint_empty_left D)
  · refine ⟨exhaleA .unit F, _, rfl, ?_⟩
    intro g w j
    refine ⟨?_, fun st => ?_⟩
    · intro hf
      have ok := withGhostT_step_exhale_of (M₀ := mach 𝔸) Heap.w1 hd (join_comm j) hm
      exact Option.some_ne_none _ (ok.symm.trans hf)
    · obtain ⟨_, hm', j', rfl⟩ := exhale_step_state Heap.w1 hd st
      obtain rfl := (hd j' (join_comm j) hm' hm).2
      exact ⟨rfl, rfl, join_comm (join_emp _)⟩

private theorem return_support : Supports (↑(∅ : Finset 𝔸) : Set 𝔸)
    (Tree.ret PUnit.unit : (model 𝔸).T PUnit) := fun π _ => Tree.smul_ret π _

private theorem finish {c : (model 𝔸).T PUnit} {h k : Heap 𝔸}
    (a : Atom (model 𝔸).Mt (c.bind fun _ => Tree.ret PUnit.unit) h (Tree.ret PUnit.unit) k) :
    Atom (model 𝔸).Mt c h (Tree.ret PUnit.unit) k := by
  rw [← Tree.bind_ret c]
  exact a

private theorem test_atoms (l : 𝔸) :
    let x := (model 𝔸).exhale .unit (ptF l (.num 0))
    let i := Heap.single l (.num 0)
    Atom (model 𝔸).Mt (testCell l) emp x i ∧
      Atom (model 𝔸).Mt x i (Tree.ret PUnit.unit) emp := by
  have hd : (ptF l (.num 0)).Determinate := by
    rintro w g h g' h' x y j j' rfl rfl
    exact ⟨rfl, join_cancel j j'⟩
  exact ⟨atom_take l (.num 0) (supports_exhaleT (supp_ptF l (.num 0))),
    finish (atom_give hd rfl return_support)⟩

private theorem refill_atoms (l : 𝔸) (old v : Val 𝔸) :
    Atom (model 𝔸).Mt (refillCell l v) (Heap.single l old) (inhalePtT l v) emp ∧
      Atom (model 𝔸).Mt (inhalePtT l v) emp (Tree.ret PUnit.unit) (Heap.single l v) := by
  exact ⟨atom_give (ptAnyF_determinate l) ⟨old, rfl⟩ (supports_inhaleT (supp_ptF l v)),
    finish (atom_take l v return_support)⟩

private theorem ret_inv :
    (model 𝔸).Mt.PersInv (fun (c : (model 𝔸).T PUnit) _ => c = Tree.ret PUnit.unit) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ _ _ _ _ rfl _ st
    exact ((model 𝔸).Mt.not_step_ret st).elim
  · rintro _ _ _ _ _ _ _ _ _ _ _ rfl _ st
    exact ((model 𝔸).Mt.not_step_ret st).elim
  · rintro _ _ _ _ _ _ rfl _ eq
    exact (Tree.ret_ne_node _ _ _ eq).elim

private theorem persistent {c x : (model 𝔸).T PUnit} {h i k : Heap 𝔸}
    (a : Atom (model 𝔸).Mt c h x i) (b : Atom (model 𝔸).Mt x i (Tree.ret PUnit.unit) k) :
    ∃ J, (model 𝔸).Mt.PersInv J ∧ J c h := by
  exact ⟨_, a.persInv (b.persInv ret_inv rfl) (.inl ⟨rfl, rfl⟩), .inl ⟨rfl, rfl⟩⟩

theorem valley_trace (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    let M := (model 𝔸).Mt
    let E := M.threadEnv emp PUnit
    let h := Heap.single l old
    let k := Heap.single l v
    let i := Heap.single l (.num 0)
    let q : E.Q := (testCell l, emp, emp)
    let p : E.Q := ((model 𝔸).exhale .unit (ptF l (.num 0)), i, i)
    let r : E.Q := (Tree.ret PUnit.unit, emp, emp)
    Trace M E D (refillCell l v) h q ∅ ∅ (Tree.ret PUnit.unit) k r
      [h, emp, k] [q, p, r] [(∅, true), (∅, true)] ∧ ¬ Cov E.Fits [h, k] [q, p, r] := by
  intro M E h k i q p r
  obtain ⟨a, b⟩ := refill_atoms l old v
  obtain ⟨f, g⟩ := test_atoms l
  have mv : E.move q ∅ true p := ⟨Mobile.alone f.mobile, join_emp _, Finset.disjoint_empty_left _⟩
  have mv' : E.move p ∅ true r := ⟨Mobile.alone g.mobile, join_emp _, Finset.disjoint_empty_left _⟩
  have je := join_emp (emp : Heap 𝔸)
  have ji := join_comm (join_emp i)
  constructor
  · have t : Trace M E D (refillCell l v) h q (∅ ∪ (∅ ∪ ∅)) (∅ ∪ (∅ ∪ ∅)) (Tree.ret PUnit.unit) k r
        [h, emp, k] [q, p, r] [(∅, true), (∅, true)] := by
      refine .step (join_emp h) (Mobile.alone a.mobile) je (Finset.disjoint_empty_left _) ?_
      refine .move ⟨_, je⟩ mv ji (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) ?_
      refine .move ⟨_, ji⟩ mv' je (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) ?_
      exact .step je (Mobile.alone b.mobile) (join_emp k) (Finset.disjoint_empty_left _)
        (.refl _ _ ⟨_, join_emp k⟩)
    simpa only [Finset.union_empty] using t
  · have clash (v : Val 𝔸) : ¬ E.Fits (Heap.single l v) p := by
      rintro ⟨w, j⟩
      exact Heap.not_mem_right j (l := l) (by simp) (by change l ∈ i.dom; simp [i])
    intro cv
    cases cv with
    | move _ next => exact clash old next.head
    | step _ next =>
      cases next with
      | move _ next => exact clash v next.head

theorem refill_exit (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    (model 𝔸).Mt.PExits D (refillCell l v) (testCell l) (Heap.single l old) ∅
      PUnit.unit PUnit.unit (Heap.single l v) := by
  obtain ⟨a, b⟩ := test_atoms l
  obtain ⟨_, hj, he⟩ := persistent a b
  have run := (valley_trace l old v D).1.runs.exits rfl
  obtain ⟨_, j, ex⟩ := run.pool Heap.w1 hj rfl rfl he (join_emp emp) (join_emp _)
  rw [join_func j (join_emp _), Finset.union_empty] at ex
  exact ex

private theorem retained {D B : Finset 𝔸} {c t : (model 𝔸).T PUnit} {w w' : Heap 𝔸} {y z : PUnit}
    (v : Val 𝔸) (ex : (model 𝔸).Mt.PExits D c t w B y z w') (ht : t = testCell l)
    (hc : c = writeT l v ∨ c = Tree.ret PUnit.unit) (hw : l ∈ w.dom) : False := by
  have test := (test_atoms l).1
  induction ex with
  | ret => exact (model 𝔸).Mt.not_step_ret (ht.symm ▸ Mobile.alone test.mobile)
  | step hs _ _ ih =>
    cases hs with
    | right st =>
      obtain ⟨_, _, j⟩ := test.next (join_comm (join_emp _)) (ht ▸ st)
      exact Heap.not_mem_right j (by simp) hw
    | left st =>
      rcases hc with rfl | rfl
      · have a := finish (write_atom hw v return_support)
        obtain ⟨_, rfl, j⟩ := a.next (join_emp _) st
        exact ih ht (.inr rfl) (mem_dom_left j (by simp))
      · exact (model 𝔸).Mt.not_step_ret st

theorem write_no_exit (l : 𝔸) (old v : Val 𝔸) (D B : Finset 𝔸) (y z : PUnit) (w : Heap 𝔸) :
    ¬ (model 𝔸).Mt.PExits D (writeT l v) (testCell l) (Heap.single l old) B y z w :=
  fun ex => retained v ex rfl (.inl rfl) (by simp)

theorem refill_safe (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    ¬ PoolFault (model 𝔸).Mt false D (refillCell l v) (testCell l) (Heap.single l old) := by
  obtain ⟨a, b⟩ := refill_atoms l old v
  obtain ⟨j, hj, hc⟩ := persistent a b
  obtain ⟨f, g⟩ := test_atoms l
  obtain ⟨k, hk, ht⟩ := persistent f g
  rintro ⟨_, _, _, run, _, fault⟩
  obtain ⟨safe, safe'⟩ := run.safe hj hk hc ht (join_emp emp) (join_emp _)
  rcases fault with ⟨_, _, node, hf⟩ | ⟨_, _, node, hf⟩
  · exact safe _ _ node hf
  · exact safe' _ _ node hf

theorem write_stalls (l : 𝔸) (old v : Val 𝔸) (D : Finset 𝔸) :
    ¬ PoolFault (model 𝔸).Mt false D (writeT l v) (testCell l) (Heap.single l old) ∧
      ¬ (model 𝔸).Mt.PDiv D (writeT l v) (testCell l) (Heap.single l old) := by
  obtain ⟨f, g⟩ := test_atoms l
  have a := finish (write_atom (h := Heap.single l old) (l := l) (by simp) v return_support)
  constructor
  · obtain ⟨k, hk, ht⟩ := persistent f g
    rintro ⟨_, _, _, run, _, fault⟩
    obtain ⟨safe, safe'⟩ := run.safe (a.persInv ret_inv rfl) hk (.inl ⟨rfl, rfl⟩)
      ht (join_emp emp) (join_emp _)
    rcases fault with ⟨_, _, node, hf⟩ | ⟨_, _, node, hf⟩
    · exact safe _ _ node hf
    · exact safe' _ _ node hf
  · have nt : testCell l ≠ ⊥ := fun eq => (model 𝔸).Mt.not_step_bot (eq ▸ Mobile.alone f.mobile)
    have stuck : ∀ {w B t w'}, l ∈ w.dom → ¬ (model 𝔸).Mt.Step (testCell l) w B t w' := by
      intro w B t w' hw st
      obtain ⟨_, _, j⟩ := f.next (join_comm (join_emp _)) st
      exact Heap.not_mem_right j (by simp) hw
    intro div
    rcases div.unfold with eq | eq | ⟨_, _, _, _, st, _, tail⟩
    · exact (model 𝔸).Mt.not_step_bot (eq ▸ Mobile.alone a.mobile)
    · exact nt eq
    cases st with
    | right s => exact stuck (by simp) s
    | left s =>
      obtain ⟨_, rfl, j⟩ := a.next (join_emp _) s
      rcases tail.unfold with eq | eq | ⟨_, _, _, _, st', _, _⟩
      · exact Tree.bot_ne_ret _ eq.symm
      · exact nt eq
      cases st' with
      | right s => exact stuck (mem_dom_left j (by simp)) s
      | left s => exact (model 𝔸).Mt.not_step_ret s

private theorem supports_seq {a b : (model 𝔸).T PUnit} (ha : Supports (↑D : Set 𝔸) a)
    (hb : Supports (↑D : Set 𝔸) b) : Supports (↑D : Set 𝔸) (a.bind fun _ => b) := by
  rw [← Set.union_self (↑D : Set 𝔸)]
  exact Tree.supports_bind ha (fun π hπ _ => hb π hπ)

theorem refill_ne_write (l : 𝔸) (old v : Val 𝔸) :
    let I := model 𝔸
    I.Mt.out (I.sch.inter (refillCell l v) (testCell l)) (Heap.single l old) ≠
      I.Mt.out (I.sch.inter (writeT l v) (testCell l)) (Heap.single l old) := by
  intro I eq
  let s : I.Mt.Sched :=
    { ch := I.sch.ch, l := I.sch.l, r := I.sch.r, ne := I.sch.ne,
      fix_ch := I.sch.fix_ch, fix_res := I.sch.fix_res, step_eq := fun w => mt_step .ch .unit w }
  let D : Finset 𝔸 := insert l (supp old ∪ supp v)
  have hl : l ∈ D := by simp [D]
  have hv : supp v ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hh : supp (Heap.single l old) ⊆ D := by
    rw [Heap.supp_single]
    exact Finset.insert_subset_insert _ Finset.subset_union_left
  have hF := (supp_ptF l v).trans (Finset.insert_subset hl hv)
  have h0 : supp (ptF l (.num 0)) ⊆ D :=
    (supp_ptF l _).trans (Finset.insert_subset hl (by rw [Val.supp_num]; exact Finset.empty_subset _))
  have ht : Supports (↑D : Set 𝔸) (testCell l) :=
    supports_seq (supports_inhaleT h0) (supports_exhaleT h0)
  have gr : Known D (refillCell l v) (testCell l) (Heap.single l old) :=
    ⟨supports_seq (supports_exhaleAnyT hl) (supports_inhaleT hF), ht, hh⟩
  have gw : Known D (writeT l v) (testCell l) (Heap.single l old) := ⟨supports_writeT hl hv, ht, hh⟩
  have hr := (Silmaril.SSA.SpawnLaws.faults_inter_iff s mt_equivariant mt_noInvent gr).not.mpr
    (refill_safe l old v D)
  obtain ⟨_, matchEx⟩ := out_eq_iff'.mp eq
  let o := Res.mk (∅ : Finset 𝔸) ((PUnit.unit, PUnit.unit), Heap.single l v)
  have good := (s.exitsTo_inter_iff mt_equivariant mt_noInvent gr o).mpr
    ⟨_, _, _, _, refill_exit l old v D, rfl⟩
  have bad := ((matchEx hr).1 o).mp good
  obtain ⟨_, _, _, _, ex, _⟩ := (s.exitsTo_inter_iff mt_equivariant mt_noInvent gw o).mp bad
  exact write_no_exit _ _ _ _ _ _ _ _ ex

end SSA.MergeRuns.Proofs
