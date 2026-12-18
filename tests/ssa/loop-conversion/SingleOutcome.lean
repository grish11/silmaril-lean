module

import Silmaril.SSA.LoopConversion.SilentTransfer.Single.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms

/-!
# A fresh detached child on every loop backedge

Independent client of Neel Krishnaswami's SSA-v2 model. Adapts the
store and fork calculations in `LossDescent.lean`. The parameter is
a location and the last child ID. The conversion stores zero and
forgets that ID. The original round converts, forks and detaches.
The new round stores one then zero, forks, detaches and converts.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../docs/ssa/ssa-v2/comparisons/loop-single-outcome.md).
-/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Pool.UniformSwap Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private abbrev E := PoolOrders.SC.Std.poolEq ℕ
private abbrev key : sigD16.LTy := .arr (.prod (.base .loc) (.base .tid))

private def J : LTyR (thr ℕ).parts [] key :=
  .arr _ ⟨fun γ => {q | γ.2.1 ∈ q.1.1.dom}, fun _ _ _ h => smul_mem_dom.mpr h⟩ Fx.none

private abbrev K := holds (A := ℕ) 0

private def conv : Label (A := ℕ) loc key :=
  .slet (put 0) (.lam (.app .stoup (.letpair (.var .z) (.var (.s .z)))))

private theorem convert (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    conv.den γ x = (put 0).den γ x.1 :=
  (show conv.den γ x = Tree.bind (Tree.ret x.1) ((put 0).den γ) by rfl').trans (Tree.ret_bind ..)

private theorem stored (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    Labels.base conv γ x = Store.write x.1 (.num 0) x.1 := by
  rw [Labels.base, convert, ← Labels.base, put_base]

private theorem valid : CValidLabT K conv J := by
  let cell : LTyR (thr ℕ).parts [] loc :=
    .arr _ ⟨fun γ => {q | γ.2 ∈ q.1.1.dom}, fun _ _ _ h => smul_mem_dom.mpr h⟩ Fx.none
  intro γ x p mem D hs hp
  rw [convert]
  exact put_owned 0 (M := cell) (fun _ _ _ h => h) γ x.1 p mem D
    (Finset.union_subset (Finset.subset_union_left.trans hs) (by
      rw [supp_prod x.1 x.2] at hs
      exact Finset.subset_union_left.trans (Finset.subset_union_right.trans hs))) hp

private theorem priv : Labels.Private conv := by
  refine ⟨⟨(put_private 0).1, trivial⟩, fun γ x => ?_⟩
  rw [Labels.base, convert]
  exact (put_private 0).2 γ x.1

private theorem one : Labels.Single J conv := by
  rintro γ x w ⟨τ, o, mem⟩
  rw [stored]
  exact Store.write_one mem

private theorem ends : Terminates J conv := terminates_of_total priv valid

private def spawn : Label (A := ℕ) (.prod done key) loc :=
  .lam (.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.detach (.var .z) (.app (.snd .stoup) (.pair (.var (.s .z)) (.var .z)))))

private abbrev Result := Unit ⊕ (ℕ × ℕ)
private abbrev Code := (thr ℕ).Tr Result
private abbrev f (x : ℕ) := (UniformReserve.nothing (Γ := [.base .loc])).at ((), x)

private def release {X : Type} (i : ℕ) (next : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .detach, i⟩ fun _ => next

private def launch {X : Type} (x : ℕ) (next : ℕ → (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inr .fork, (f x, f x)⟩ (Sum.elim (fun i => release i (next i)) fun _ => Tree.stopT)

private theorem den (x : ℕ) : spawn.den () x = launch x (fun i => Tree.ret (.inr (x, i))) := by
  let back : CTm (thr ℕ) [.base .tid, .base .loc]
      (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.prod done key) .reg :=
    .app (.snd .stoup) (.pair (.var (.s .z)) (.var .z))
  change (CTm.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.detach (.var .z) back)).den ((), x) = _
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change (CTm.detach (.var .z) back).den (((), x), (thr ℕ).tidN.of i) = _
    erw [Ref.CTm.den_detach]
    rfl'
  exact Tree.ret_bind _ _

private theorem vs : CValidLab (.prod output J) spawn K := by
  rintro ⟨⟩ x p mem D hx _
  have hs := ((spawn.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [den, launch] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeD_forkRev hs (thr_precise _) unit (join_comm (join_emp _))
  intro i _
  constructor
  · change (model ℕ).Mt.SafeDRev _ _ _ _ (Tree.stopT : Code) _
    rw [Tree.stopT_eq]
    exact safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) unit
  intro pp j
  have wh : Supports (↑(insert i D) : Set ℕ) (release i (Tree.ret (.inr (x, i)) : Code)) := by
    have h := Tree.supports_node_sub hs (Sum.inl i)
    erw [supp_inl, Nom.supp_name] at h
    simpa using h
  apply safeD_detachRev wh j (fun _ e => e)
  refine safeD_retRev ?_ ⟨∅, Heap.mem_dom_of_eq_some mem⟩
  exact (Tree.supports_node_sub wh PUnit.unit).mono (Finset.coe_subset.mpr
    (Finset.union_subset subset_rfl (supp_subset (fun _ _ => rfl))))

private abbrev t : Label (A := ℕ) (.prod done key) key := .slet spawn conv
private abbrev plain : Label (A := ℕ) (.prod done loc) loc := .slet (Labels.edge conv) spawn
private abbrev u : Label (A := ℕ) (.prod done loc) loc := .slet plain ((put 1).ssubst (put 0))
private abbrev left : Label (A := ℕ) done key := .fix .stoup t
private abbrev right : Label (A := ℕ) done key := conv.ssubst (.fix .stoup u)

private theorem idEq {m} (M : LTyR (thr ℕ).parts [] m) :
    CEqLab (ξ := Comp.all9BA []) E M .stoup .stoup M :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret M)

private theorem edgeValid : CEqLab E (.prod output K) (Labels.edge conv) (Labels.edge conv) (.prod output J) := by
  have i := idEq (.prod output K)
  apply i.fst.pair
  intro γ x p mem D hx hp
  rw [← CTm.den_slet_beta]
  exact (i.snd.slet (CEqLab.refl equivariantD16 Heap.w1 valid.forget)) γ x p mem D hx hp

private theorem vt : CValidLab (.prod output J) t J :=
  ((CEqLab.refl (E := E) equivariantD16 Heap.w1 vs).slet (CEqLab.refl equivariantD16 Heap.w1 valid.forget)).left

-- Two stores restoring the owned value are semantically invisible.
private theorem restored : CEqLab E (.prod output K) plain u K := by
  have p : CEqLab E (.prod output K) plain plain K := edgeValid.slet (CEqLab.refl equivariantD16 Heap.w1 vs)
  intro γ x q mem D hx hp
  have both := (p.slet (undo 0 1).symm) γ x q mem D hx hp
  rw [CTm.den_stoup_slet] at both
  exact both

private theorem vu : CValidLab (.prod output K) u K := restored.right

private theorem square : UniformDer.Square E output J K t u conv := by
  intro γ x p mem D hx hp
  have both := (restored.slet (CEqLab.refl equivariantD16 Heap.w1 valid.forget)) γ x p mem D hx hp
  change RelAt E _ _ _ ((t.ssubst (Labels.edge conv)).den γ x) ((conv.ssubst u).den γ x) _
  rw [← CTm.den_slet_beta, ← CTm.den_slet_beta, CTm.den_slet_assoc (Labels.edge conv) spawn conv]
  exact both

private theorem loops : CEqLab E output left right J :=
  simulation_of_single (idEq output).left vt vu valid.forget priv ends one square

private theorem viaContract : CEqLabRuns (poolEqRuns ℕ) output left right J :=
  StandardClosedRuns.Institution.label_iff.mp
    (simulation_contract_of_single (idEq output).left vt vu valid.forget priv ends one square)

private theorem openRA : RAOpenRuns.Equation (RAV.overT ℕ) (thr ℕ).sem
    (Label.ty output J) ∅ (Label.fill left) (Label.fill right) :=
  simulation_ra_of_single (idEq output).left vt vu valid.forget priv ends one square (RAV.overT ℕ)

private theorem closedRA : RARunContexts.CtxEq (RAV.overT ℕ) (thr ℕ).sem
    (Label.ty output J) ∅ (Label.fill left) (Label.fill right) :=
  simulation_ra_closed_of_single (idEq output).left vt vu valid.forget priv ends one square (RAV.overT ℕ)

-- The store is impure. Fork makes both rounds nonlocal.
private theorem effects : ¬ conv.Pure ∧ ¬ t.Local ∧ ¬ u.Local := by
  refine ⟨?_, fun ht => ht.1, fun hu => hu.1.2⟩
  intro pure
  obtain ⟨_, eq, _⟩ := pure.exists_map ()
  have bad := eq (0, 1)
  rw [convert, put_den, Store.write, Tree.thrF_node] at bad
  exact Tree.ret_ne_node _ _ _ bad.symm

private abbrev memory : Part ℕ (Heap ℕ) (thr ℕ).Fml := (Heap.single 0 (.num 0), emp)
private abbrev entry (i : ℕ) : Entry ℕ key := ((0, i), memory)
private abbrev names (i : ℕ) : Finset ℕ := {0, 3, i}
private abbrev still (X : Type) := Pool.Env.still X (emp : Part ℕ (Heap ℕ) (thr ℕ).Fml)
private abbrev watch := still Result
private abbrev State (X : Type) := Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml X
private abbrev Config := State Result
private abbrev system (X : Type) [Nominal ℕ X] := sys (model ℕ).Mt (thr ℕ).sem (still X)
private abbrev run := system Result
private abbrev batch (n i : ℕ) : Code := Tree.rounds (t.den ()) n (0, i)
private abbrev initial (n i : ℕ) : Config := Cfg.one Tbl.nil 3 (batch n i) memory none

private theorem admittedHere (i : ℕ) : (memory, Obs.none) ∈ J.at () (0, i) := by
  exact (show 0 ∈ memory.1.dom by simp)

private theorem admitted (i : ℕ) : entry i ∈ postD J () Obs.none := ⟨∅, admittedHere i⟩

private theorem known (i : ℕ) : supp (entry i) ⊆ names i := by
  dsimp only [entry, memory]
  rw [supp_prod, supp_prod, supp_prod, Heap.supp_single, Val.supp_num,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)]
  simp [Nom.supp_name, names, Finset.insert_subset_iff]

private theorem support (i : ℕ) : supp (entry i).1 ∪ supp memory ⊆ names i := by
  simpa only [entry, supp_prod] using known i

private theorem input (i : ℕ) : supp (𝔸 := ℕ) (() : (model ℕ).env []) ∪ supp (entry i).1 ⊆ names i :=
  Finset.union_subset (supp_subset fun _ _ => rfl) (Finset.subset_union_left.trans (support i))

private theorem owns (i : ℕ) : supp (𝔸 := ℕ) memory ⊆ names i :=
  Finset.subset_union_right.trans (support i)

private theorem start (i : ℕ) {X : Type} [Nominal ℕ X] : Start (still X) (names i) Tbl.nil 3 memory none .unit :=
  start_still (by simp [supp_emp]) (by simp [names]) (owns i)

private theorem lost {i : ℕ} (hi : i ≠ 0) : LostName conv () (entry i) i := by
  refine ⟨0, memory.1.set 0 (.num 0), ?_, ?_⟩
  · rw [stored, Store.write_exit (by simp)]
    exact ⟨rfl, rfl⟩
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  dsimp only [entry, memory]
  rw [no, SSA.Std.set_single, supp_prod, supp_prod, Heap.supp_single, Val.supp_num,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)]
  simp [Nom.supp_name, hi]

private def writeThen {X : Type} (next : (thr ℕ).Tr X) : (thr ℕ).Tr X :=
  Tree.node ⟨.inl (.inl SEOpD16.write), (0, .num 0)⟩ fun _ => next

private theorem putNext {X : Type} (n : ℕ) (k : ℕ → (thr ℕ).Tr X) :
    Tree.bind ((put n).den () 0) k =
      Tree.node ⟨.inl (.inl SEOpD16.write), (0, .num n)⟩ fun _ => k 0 := by
  rw [put_den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model ℕ).sig) (.inl SEOpD16.write) (0, .num n), Tree.bind_node]
  simp only [Tree.thrF_ret, Tree.ret_bind]

private theorem body (i : ℕ) :
    t.den () (0, i) = writeThen (launch 0 fun a => Tree.ret (.inr (0, a))) := by
  change Tree.bind (conv.den () (0, i)) (spawn.den ()) = _
  rw [convert, putNext, den]
  rfl

private theorem follow {X : Type} (k : Result → (thr ℕ).Tr X) (i : ℕ) :
    Tree.bind (t.den () (0, i)) k = writeThen (launch 0 fun a => k (.inr (0, a))) := by
  rw [body, writeThen, Tree.bind_node]
  refine congrArg _ (funext fun _ => ?_)
  erw [launch, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | _)
  · change Tree.bind (release a (Tree.ret (.inr (0, a)))) k = release a _
    erw [release, Tree.bind_node]
    exact congrArg _ (funext fun _ => Tree.ret_bind _ k)
  exact Tree.stopT_bind k

private theorem unroll (n i : ℕ) : batch (n + 1) i = writeThen (launch 0 (batch n)) :=
  (Tree.rounds_succ ..).trans (follow _ i)

private theorem pending : ¬ Joined ∅ (t.den () (0, 1)) := by
  intro h
  rw [body] at h
  have det := (joined_node.mp ((joined_node.mp h).2 PUnit.unit)).2 (.inl 2)
  have ret := (joined_node.mp det).2 PUnit.unit
  have empty : insert 2 (∅ : Finset ℕ) = ∅ := (ret 1).1 _ rfl
  simp at empty

-- Preserve all fitting peers. Choose the child outside the occupied
-- slots, known names, global heap and an extra finite set.
private theorem writeOut :
    (model ℕ).Mt.LOut (.inl SEOpD16.write) (0, .num 0) memory.1 ∅ PUnit.unit memory.1 := by
  have action : (model ℕ).Mt.step (writeA 0 (.num 0)) memory.1 = some {Res.mk ∅ (PUnit.unit, memory.1)} := by
    refine ((mt_step SEOpD16.write (0, .num 0) memory.1).trans (step_writeD16 ..)).trans ?_
    rw [ite_eq_left (by simp), SSA.Std.set_single]
    rfl
  exact ⟨fun e => Option.some_ne_none _ (action.symm.trans e), Finset.disjoint_empty_left _,
    emp, _, _, join_emp _, ⟨_, action, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩, join_emp _⟩

private theorem advance {X : Type} [Nominal ℕ X] (s D : Finset ℕ) (σ : State X) (next : ℕ → (thr ℕ).Tr X)
    (fit : Fits (thr ℕ).sem σ emp)
    (here : σ.pool.val 3 = some (writeThen (launch 0 next), memory)) :
    ∃ U ρ a, (system X).SReach (D, σ, .unit) (U, ρ, .unit) ∧ Fits (thr ℕ).sem ρ emp ∧
      ρ.pool.val 3 = some (next a, memory) ∧ ρ.pool.dom = insert a σ.pool.dom ∧
      ρ.th.val a = none ∧ a ∉ σ.pool.dom ∧ a ∉ s := by
  obtain ⟨z, fit⟩ := fit
  obtain ⟨r, rest, j⟩ := Cfg.take_thr fit.prod here
  obtain ⟨w, jw, step⟩ := LOut.move Heap.w1 (Store.write_stable 0 (.num 0)).1 writeOut j.1
    (Finset.disjoint_empty_left _)
  let mid := σ.setThr 3 (launch 0 next) memory
  let learns : Finset ℕ := supp z.1 ∪ supp (PUnit.unit, w)
  have write : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 3 ∅ learns mid :=
    .base here rest j step jw
  obtain ⟨z', fm⟩ := write.fits ⟨_, fit⟩
  let V := D ∪ learns ∪ supp z.1
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset
    (s ∪ (V ∪ supp z'.1) ∪ mid.pool.dom ∪ mid.out.dom ∪ mid.th.dom ∪ z'.2.2.2.dom)
  simp only [Finset.mem_union, not_or] at fresh
  obtain ⟨⟨⟨⟨⟨hs, hk⟩, hp⟩, ho⟩, he⟩, hr⟩ := fresh
  have apart : Disjoint {a} (V ∪ supp z'.1) := by simp [hk.1, hk.2]
  let F := f 0
  let B := mid.toTbl.thIns a (F, .running)
  let owned := (memory.1, (hdl (Heap ℕ) a F).2)
  have split : Join memory (hdl (Heap ℕ) a F) owned := ⟨join_emp _, join_comm (join_emp _)⟩
  let c := ((((mid.setThr a Tree.stopT emp).withTbl B).setThr 3 (release a (next a)) owned).setTok a F)
  have fork : Pool.Step (model ℕ).Mt (thr ℕ).sem mid emp 3 {a} {a} c :=
    .fork (show mid.pool.val 3 = some (launch 0 next, memory) from FMap.val_insert_self ..)
      (thr_precise F) rfl (join_comm (join_emp _)) hp ho (.fork a F (FMap.val_eq_none he) split) fm.prod hr
  let ρ := (c.withTbl (B.thDel a)).setThr 3 (next a) memory
  have detach : Pool.Step (model ℕ).Mt (thr ℕ).sem c emp 3 ∅ ∅ ρ :=
    .detach (show c.pool.val 3 = some (release a (next a), owned) from FMap.val_insert_self ..)
      (.detach a F .running split (fun _ h => h) (FMap.val_insert_self ..) rfl)
  obtain ⟨_, fc⟩ := fork.fits ⟨_, fm⟩
  refine ⟨_, ρ, a, ((Relation.ReflTransGen.single (r := (system X).step)
    (EStep.mk (D := D) (q := .unit) (part := (still X).part) fit write (Finset.disjoint_empty_left _))).tail
      (.mk fm fork apart)).tail (.mk fc detach (Finset.disjoint_empty_left _)),
    detach.fits ⟨_, fc⟩, FMap.val_insert_self .., ?_, FMap.val_erase_self .., ?_, hs⟩
  · change insert 3 (insert 3 (insert a (insert 3 σ.pool.dom))) = _
    simp [Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some here), FMap.mem_dom_of_eq_some here]
  exact fun h => hp (Finset.mem_insert_of_mem h)

-- Run n+1 consecutive rounds before the return. The root leaves and
-- n+1 new peers remain. The last ID is detached and outside s.
private theorem execute (n : ℕ) (s D : Finset ℕ) (i : ℕ) (σ : Config)
    (fit : Fits (thr ℕ).sem σ emp) (here : σ.pool.val 3 = some (batch (n + 1) i, memory)) :
    ∃ U ρ a, run.SReach (D, σ, .unit) (U, ρ, .unit) ∧ ρ.out.val 3 = some (.inr (0, a), memory) ∧
      ρ.pool.dom.card = σ.pool.dom.card + n ∧ a ∈ ρ.pool.dom ∧ ρ.th.val a = none ∧ a ∉ s := by
  induction n generalizing D i σ with
  | zero =>
    rw [unroll] at here
    obtain ⟨V, c, a, path, ⟨_, fc⟩, root, dom, detached, hp, hs⟩ := advance s D σ _ fit here
    let ρ := (c.dropThr 3).putOut 3 (.inr (0, a)) memory
    have ret : Pool.Step (model ℕ).Mt (thr ℕ).sem c emp 3 ∅ ∅ ρ := .ret root
    have hn : a ≠ 3 := fun e => hp (e.symm ▸ FMap.mem_dom_of_eq_some here)
    refine ⟨_, ρ, a, path.tail (.mk fc ret (Finset.disjoint_empty_left _)),
      FMap.val_insert_self .., ?_, ?_, detached, hs⟩
    · change (c.pool.dom.erase 3).card = _
      rw [Finset.card_erase_of_mem (FMap.mem_dom_of_eq_some root), dom, Finset.card_insert_of_notMem hp]
      rfl
    change a ∈ c.pool.dom.erase 3
    simp [dom, hn]
  | succ n ih =>
    rw [unroll] at here
    obtain ⟨V, c, a, path, fc, root, dom, _, hp, _⟩ := advance s D σ _ fit here
    obtain ⟨U, ρ, b, rest, out, count, live, detached, hs⟩ := ih V a c fc root
    refine ⟨U, ρ, b, path.trans rest, out, ?_, live, detached, hs⟩
    rw [count, dom, Finset.card_insert_of_notMem hp]
    omega

-- A single admitted start works at every positive batch length.
private theorem live (i n : ℕ) :
    ∃ U ρ a, run.SReach (names i, initial (n + 1) i, .unit) (U, ρ, .unit) ∧
      ρ.out.val 3 = some (.inr (0, a), memory) ∧ ρ.pool.dom.card = n + 1 ∧
      a ∈ ρ.pool.dom ∧ ρ.th.val a = none ∧ a ∉ names i ∧ LostName conv () (entry a) a := by
  obtain ⟨U, ρ, a, path, out, count, child, detached, fresh⟩ :=
    execute n (names i) (names i) i (initial (n + 1) i) ⟨_, fitsAt_one (join_emp _)⟩ (FMap.val_single_self ..)
  refine ⟨U, ρ, a, path, out, ?_, child, detached, fresh, lost (fun e => fresh (by simp [names, e]))⟩
  change ρ.pool.dom.card = ({3} : Finset ℕ).card + n at count
  simpa [Nat.add_comm] using count

private theorem notDrained : ¬ DrainedBatches (supp (𝔸 := ℕ) (() : (model ℕ).env []))
    (postD J () Obs.none) (t.den ()) := by
  intro h
  obtain ⟨m, hm, test⟩ := h watch _ _ _ _ _ _ _ (input 1) (admitted 1) (start 1) ⟨_, fitsAt_one (join_emp _)⟩ 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨U, ρ, a, path, out, _, child, _⟩ := live 1 n
  rw [test _ _ _ _ _ path.reach out] at child
  exact Finset.notMem_empty _ child

private theorem again (i : ℕ) : ∃ a, NewLoss J t conv () Obs.none (entry a) (entry i) := by
  obtain ⟨U, ρ, a, path, out, _, _, _, fresh, erase⟩ := live i 0
  have back : Feedback t () (entry i) (entry a) :=
    ⟨watch, inferInstance, names i, .unit, 3, Tbl.nil, none, (U, ρ, .unit), input i, start i,
      ⟨_, fitsAt_one (join_emp _)⟩, path.reach, out⟩
  exact ⟨a, admitted i, entry i, admitted i, .refl, .single back, admitted a,
    a, fun h => fresh (known i h), erase⟩

private theorem noDescent : ¬ WellFounded (NewLoss J t conv () Obs.none) := by
  intro wf
  obtain ⟨x, ⟨i, rfl⟩, minimal⟩ := wf.has_min (Set.range entry) ⟨entry 1, 1, rfl⟩
  obtain ⟨a, step⟩ := again i
  exact minimal _ ⟨a, rfl⟩ step

-- The older retention and bounded-feedback tests also fail.
private theorem notRetained : ¬ Retains J conv := by
  intro h
  obtain ⟨_, _, ex, erase⟩ := lost (show 1 ≠ 0 by decide)
  exact (Finset.mem_sdiff.mp erase).2 (h () _ _ (admittedHere 1) _ _ ex (Finset.mem_sdiff.mp erase).1)

private theorem notBounded : ¬ FeedbackWithin J t := by
  intro h
  have b := h () Obs.none (names 1) (0, 1) memory (supp_subset fun _ _ => rfl) ⟨admitted 1, known 1⟩
  have v := b.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  obtain ⟨U, ρ, a, path, out, _, _, _, fresh, erase⟩ := live 1 0
  have once : batch 1 1 = t.den () (0, 1) := by rw [unroll, body]; rfl
  unfold initial at path
  rw [once] at path
  have ok := v.runs watch _ _ 3 _ _ subset_rfl (start 1) (stopOk_empty _) ⟨_, fitsAt_one (join_emp _)⟩ U ρ _ path.reach
  exact fresh ((ok.out _ _ _ out).2.2 erase.mem)

-- Look at the actual unbounded loop. The second instruction of the
-- transformed loop is a store. The original forks at that point.
private abbrev spin (i : ℕ) : (thr ℕ).Tr Unit := Tree.dagger (t.den ()) (0, i)

private theorem spinNext (i : ℕ) : spin i = writeThen (launch 0 spin) :=
  (Tree.dagger_fix ..).trans (follow _ i)

private theorem leftCode (i : ℕ) : left.den () (0, i) = spin i := Tree.bind_ret _

private theorem headsDiffer : left.den () (0, 1) ≠ right.den () (0, 1) := by
  intro same
  rw [leftCode, spinNext] at same
  unfold right at same
  rw [CTm.den_ssubst_lab, convert, putNext] at same
  have h := congrFun (Tree.node_inj same) PUnit.unit
  change launch 0 spin = Tree.bind (Tree.dagger (u.den ()) 0) Tree.ret at h
  rw [Tree.bind_ret, Tree.dagger_fix] at h
  change launch 0 spin = Tree.bind (Tree.bind (((put 1).ssubst (put 0)).den () 0) (plain.den ())) _ at h
  rw [CTm.den_ssubst_lab, Tree.bind_assoc, Tree.bind_assoc, putNext] at h
  exact Sum.inr_ne_inl (congrArg ActSig.Act.kind (Tree.node_act_inj h))

private abbrev LoopState := Finset ℕ × State Unit × (still Unit).Q

private abbrev root (p : Label (A := ℕ) done key) : State Unit :=
  Cfg.one Tbl.nil 3 (p.den () (0, 1)) memory none

-- Keep the backedges on the same execution. Each link reaches the
-- next original loop head with one extra live worker, whose ID is
-- absent from the old entry and lost on the next conversion.
private abbrev Head := {z : Finset ℕ × State Unit × ℕ //
  Fits (thr ℕ).sem z.2.1 emp ∧ z.2.1.pool.val 3 = some (spin z.2.2, memory)}

private def grows (x y : Head) : Prop :=
  let (D, σ, i) := x.val
  let (U, ρ, a) := y.val
  (system Unit).SReach (D, σ, .unit) (U, ρ, .unit) ∧
    ρ.pool.dom = insert a σ.pool.dom ∧ a ∉ σ.pool.dom ∧ ρ.th.val a = none ∧
    a ∉ supp (entry i) ∧ LostName conv () (entry a) a

private theorem repeatedLoss :
    ∃ path : ℕ → Head, (path 0).val = (names 1, root left, 1) ∧ ∀ n, grows (path n) (path (n + 1)) := by
  have next : ∀ x : Head, ∃ y, grows x y := by
    rintro ⟨⟨D, σ, i⟩, fit, here⟩
    change σ.pool.val 3 = some (spin i, memory) at here
    rw [spinNext] at here
    obtain ⟨U, ρ, a, steps, hf, freshHead, dom, detached, newID, away⟩ :=
      advance (names i) D σ spin fit here
    exact ⟨⟨(U, ρ, a), hf, freshHead⟩, steps, dom, newID, detached, fun h => away (known i h),
      lost (fun e => away (by simp [names, e]))⟩
  let first : Head := ⟨(names 1, root left, 1), ⟨_, fitsAt_one (join_emp _)⟩,
    by rw [← leftCode]; exact FMap.val_single_self ..⟩
  let path : ℕ → Head := Nat.rec first (fun _ x => (next x).choose)
  exact ⟨path, rfl, fun n => (next (path n)).choose_spec⟩

private theorem scDiv : (system Unit).Div (names 1, root left, .unit) ∧
    (system Unit).Div (names 1, root right, .unit) := by
  obtain ⟨path, first, next⟩ := repeatedLoss
  let state (n : ℕ) : LoopState := ((path n).val.1, (path n).val.2.1, .unit)
  have dl : (system Unit).Div (names 1, root left, .unit) := by
    refine ⟨fun s => ∃ n, (system Unit).SReach s (state n), ⟨0, ?_⟩, ?_⟩
    · simp only [state, first]; exact .refl
    rintro s ⟨n, steps⟩
    right
    rcases steps.cases_head with rfl | ⟨y, st, more⟩
    · obtain ⟨progress, dom, fresh, _⟩ := next n
      rcases progress.cases_head with eq | ⟨y, st, more⟩
      · have same := congrArg (fun x : LoopState => x.2.1.pool.dom) eq
        exact (fresh (by rw [same, dom]; exact Finset.mem_insert_self ..)).elim
      exact ⟨y, st, n + 1, more⟩
    exact ⟨y, st, n, more⟩
  have st := start (X := Unit) 1
  have e := divAt_iff (idEq output).left vt vu valid.forget priv ends square (E := still Unit) (r := .unit)
    (admittedHere 1) (input 1) st ⟨_, fitsAt_one (join_emp _)⟩
  exact ⟨dl, div_still_iff.mpr (divAt_still_iff.mp (e.mp (divAt_still_iff.mpr (div_still_iff.mp dl))))⟩

-- Timestamped memory realizes divergence from a current initial history.
private abbrev native := RAV.overT ℕ
private abbrev raRun := RAOpenRuns.system native (thr ℕ).sem (still Unit)
  (RAOpenRuns.external (model ℕ).sig (still Unit))

private theorem nativeDiv (p : Label (A := ℕ) done key) (v : CValidLab output p J)
    (d : (system Unit).Div (names 1, root p, .unit)) :
    raRun.Div ((names 1, root p, .unit), RAOpenRuns.History.init native memory.1) := by
  have st := start (X := Unit) 1
  have safe := v () (0, 1) (memory, Obs.none) (admittedHere 1) (names 1) (input 1) (owns 1)
  have fit : FitsAt (thr ℕ).sem (root p) emp memory := fitsAt_one (join_emp _)
  have vr := safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have ready := RAOpenRuns.start vr subset_rfl st (stopOk_empty _) ⟨_, fit⟩
    (RAOpenRuns.initial native fit.prod ((st.known vr.sup).supp_whole fit))
  exact (RAOpenRuns.div_iff RAOpenRuns.external_compatible ready).mpr d

private theorem raDiv :
    raRun.Div ((names 1, root left, .unit), RAOpenRuns.History.init native memory.1) ∧
    raRun.Div ((names 1, root right, .unit), RAOpenRuns.History.init native memory.1) :=
  ⟨nativeDiv left loops.left scDiv.1, nativeDiv right loops.right scDiv.2⟩

end
end SSA.Designated.SC.Std.PrivateStore.Repeated
