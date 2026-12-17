module

public import Silmaril.SSA.RoundNames.Receipt.Cache.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat

public theorem split (v : Val Nat) :
    @Join Resource (NomSepAlg.toSepAlg Nat) (Std.statePart (Heap.single 3 v)) key (output v) :=
  ⟨join_emp _, join_comm (join_emp _)⟩

public theorem allowed (v : Val Nat) : output v ∈ Std.Fml.sem result :=
  ⟨_, key, ⟨v, rfl⟩, rfl, split v⟩

private def combined (v : Val Nat) : Resource :=
  ((output (.num 0)).1.union (cache v).1, key.2)
private def running (v : Val Nat) : Resource :=
  ((combined v).1, emp, key.2.2.1, (runTok (Heap Nat) 0 result).2.2.2)
private def whole (v : Val Nat) : Resource :=
  ((combined v).1, frame.2.1, (running v).2.2)

private theorem product (v : Val Nat) (c : Code) :
    BigJoin ((initial v c).part frame) (initial v c).slots (whole v) := by
  have j : Join (output (.num 0)) (cache v) (combined v) :=
    ⟨⟨by change Disjoint ({3} : Finset Nat) {2}; decide, rfl⟩, join_emp _⟩
  have k : Join (runTok (Heap Nat) 0 result) (combined v) (running v) :=
    ⟨join_comm (join_emp _), join_emp _, join_comm (join_emp _), join_emp _⟩
  have l : Join frame (running v) (whole v) := ⟨join_comm (join_emp _), join_emp _, join_comm (join_emp _)⟩
  have slots : (initial v c).slots = {.rest, .env, .tok 0, .thr 0, .lock 1, .ent 0} := by
    simp [Cfg.slots, Cfg.one, initial, tokOne, table, Tbl.nil, Tbl.lkIns, Tbl.thIns]
    decide
  rw [slots]
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  refine .insert (by decide) ?_ l
  refine .insert (by decide) ?_ k
  refine .insert (by decide) ?_ j
  refine .insert (by decide) ?_ (join_emp _)
  exact .insert (by decide) .empty (join_emp _)

private theorem agreement (v : Val Nat) : (table v).Agree (whole v) := by
  constructor
  · intro a
    by_cases eq : a = 0 <;> simp [whole, frame, hdl, table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq]
  · intro a
    by_cases eq : a = 1 <;> simp [whole, running, key, cell, table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq, LockE.isHeld]
  · intro a Q hit
    by_cases eq : a = 0 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit
    subst a; subst Q
    exact FMap.val_single_self _ _
  · intro a Q p hit
    by_cases eq : a = 0 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit

private theorem good (v : Val Nat) : (table v).Good Std.Fml.sem := by
  constructor
  · intro a Q p hit
    by_cases eq : a = 1 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    exact ⟨v, rfl⟩
  · intro a Q p hit
    by_cases eq : a = 0 <;> simp [table, Tbl.nil, Tbl.lkIns, Tbl.thIns, eq] at hit
  · exact fun _ e _ => Std.precise e.1

public theorem fits (v : Val Nat) (c : Code) : Fits Std.Fml.sem (initial v c) frame :=
  ⟨whole v, product v c, agreement v, good v, Finset.disjoint_empty_right _⟩

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
