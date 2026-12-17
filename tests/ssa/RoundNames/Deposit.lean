module

import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.SSA.RoundNames.Nested.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms

/-! Replay an actual ambient deposit with a different name using the
existing nested-lock model on Neel Krishnaswami's standard heap. -/

open SSA SSA.Nom SSA.Pool SSA.SepAlg SSA.Pool.RoundNames SSA.Pool.RoundNames.Receipt
open SSA.Pool.RoundNames.Nested
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

private abbrev old := offer 2 4
private abbrev new := offer 2 5
private abbrev letter := offered 2 4 6
private abbrev keys : Set (Slot Nat) := {.lock 6}
private abbrev D : Finset Nat := {0, 1, 2, 4, 5}

private theorem edit : Outside (E := old) meaning 4 keys (Designated.SC.Std.model Nat).sig new id letter := by
  have alt : Alternate (E := old) new id letter (.node (.newlock 6 (.inl 2) (point 2 (.name 5)))) := by
    refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro _ ⟨_, _, a, eq, made, learnt, _⟩
    have : 6 = a := Option.some.inj eq
    subst a
    exact ⟨rfl, rfl, 6, rfl, made, learnt, rfl⟩
  exact Outside.newlock (p := point 2 (.name 4)) rfl alt (by simp [keys])
    (by simp [point_names]) (by simp [point_names]) ⟨rfl, rfl⟩ ⟨_, rfl⟩
    (join_emp _) (join_comm (join_emp _))

private noncomputable abbrev idle : Code Nat := Tree.ret PUnit.unit
private noncomputable abbrev cfg := Cfg.one Tbl.nil 0 idle (point 1 (.num 0)) none

private theorem valid :
    ValidRuns (machine Nat) meaning (fun _ => Set.univ) (fun _ => ∅) D idle (point 1 (.num 0)) := by
  have h : SafeRetRev (machine Nat) meaning D idle (point 1 (.num 0)) :=
    Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) (Set.mem_univ _)
  exact h.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

-- The first run deposits 4. The second reaches the same observer position,
-- with the same final reservation, without depositing 4.
example : ∃ K τ word U,
    Logged (machine Nat) meaning old [letter] [] (D, cfg, none) (K, τ, some 6) ∧
    4 ∈ deposited letter.label ∧
    PoolTraces.History.Along (machine Nat) meaning new word (D, cfg, none) (K, τ.withTbl U, some 6) ∧
    Patch meaning 4 keys τ.toTbl U ∧ ∀ e ∈ word, 4 ∉ deposited e.label := by
  have init : Start old D Tbl.nil 0 (point 1 (.num 0)) none none :=
    offer_start (by decide) (by decide) (by decide) (by decide)
  have other : Start new D Tbl.nil 0 (point 1 (.num 0)) none none :=
    offer_start (by decide) (by decide) (by decide) (by decide)
  have fits : Fits meaning cfg (old.part none) := fits_one_iff.mp (offer_fit (x := 1) (w := 4) (by decide))
  obtain ⟨z, hz⟩ := fits
  let T : Tbl Nat (Heap Nat) (Formula Nat) := Tbl.nil.lkIns 6 (.inl 2, .free (point 2 (.name 4)))
  have act : TAct meaning cfg.toTbl (old.part none) (.newlock 6 (.inl 2) (point 2 (.name 4)))
      T (old.part (some 6)) :=
    .newlock _ _ _ (precise _) rfl ⟨_, rfl⟩ (join_emp _) (join_comm (join_emp _))
  have mv : Move meaning cfg (old.part none) letter.label (cfg.withTbl T) (old.part (some 6)) :=
    .node (.node trivial act) (Finset.disjoint_empty_left _)
  have dis : Disjoint ({6} : Finset Nat) (D ∪ supp z.1) := by
    rw [Finset.union_eq_left.mpr (heap_known (init.known valid.sup) hz)]
    decide
  have path : Logged (machine Nat) meaning old [letter] [] (D, cfg, none)
      (D ∪ {6} ∪ supp z.1, cfg.withTbl T, some 6) :=
    .move letter (.refl _) (.mk hz ⟨⟨rfl, rfl, 6, rfl, rfl, rfl, rfl⟩, rfl⟩ mv (act.fitsAt_env trivial hz) dis)
  have safe := valid.runs old D none 0 Tbl.nil none (Finset.Subset.refl _) init (fun _ => rfl) ⟨z, hz⟩
  have pers := Designated.Ref.Model.mt_persAct (I := Designated.SC.Std.model Nat) Std.localActD16 Heap.w1
  obtain ⟨U, word, replay, patch, _, _, clean⟩ := Logged.replay (H := new) (E := old) (f := id) (U := Tbl.nil) pers path
    ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩ ⟨rfl, rfl⟩ (init.known valid.sup) (other.known valid.sup)
    ⟨z, hz⟩ (fun v h => (safe _ _ _ h).nofault) (fun _ h => List.mem_singleton.mp h ▸ edit) (by simp)
  exact ⟨_, _, word, U, path, by simp [letter, offered, deposited, point_names], replay, patch, clean⟩
