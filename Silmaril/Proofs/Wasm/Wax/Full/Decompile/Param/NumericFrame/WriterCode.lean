module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Grammar
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CanonicalDefs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.IntegerThms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncWriter.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open NumericBody (Frame)
open NumericBody.Frame.Wire Binary.CoreGrammar

private inductive Op : Target.BInstr → Prop
  | get k : Op (.localGet k)
  | put k : Op (.localSet k)
  | call k : Op (.call k)
  | lit t b : Op (.const (lcConst t b))
  | bin t o : Op (.binOp (tnum t o))

private theorem member {i} (h : Op i) : Frag.instr i = true := by
  cases h <;> simp [Frag.instr]

private theorem singleton {i ci} (h : Bridge.toCoreInstr i = .ok ci) :
    Bridge.toCoreInstrs [i] = .ok [ci] := by
  rw [Bridge.toCoreInstrs, h, Bridge.toCoreInstrs]; rfl

private theorem emit {i ci} (o : Op i) (h : Bridge.toCoreInstr i = .ok ci) :
    Binary.Decode.Emits (Binary.instr i) (atom ci) := by
  cases o with
  | get k =>
    rw [Bridge.toCoreInstr, Bridge.toCoreIdx] at h
    split at h <;> cases h
    rw [Binary.instr]; exact indexed _ k _ (by assumption)
  | put k =>
    rw [Bridge.toCoreInstr, Bridge.toCoreIdx] at h
    split at h <;> cases h
    rw [Binary.instr]; exact indexed _ k _ (by assumption)
  | call k =>
    rw [Bridge.toCoreInstr, Bridge.toCoreIdx] at h
    split at h <;> cases h
    exact call_bytes k (by assumption)
  | lit t b =>
    have e := (singleton h).symm.trans (toCore_lcConst t b)
    cases e
    cases t
    · exact const32 b
    · exact const64 b
  | bin t op =>
    have e := (singleton h).symm.trans (toCore_binOp t op)
    cases e
    rw [Binary.instr]
    cases t <;> cases op <;> (try rename_i s; cases s) <;> exact fun _ => rfl

private theorem sequence {bb code} (ops : ∀ i ∈ bb, Op i) (hc : Bridge.toCoreInstrs bb = .ok code) :
    Frag.list bb = true ∧ Binary.Decode.Emits (Binary.instrs bb) (code.flatMap atom) := by
  induction bb generalizing code with
  | nil =>
    rw [Bridge.toCoreInstrs] at hc
    cases hc
    exact ⟨by simp [Frag.list], OneFuncWriter.emits_instrs_nil⟩
  | cons i is ih =>
    rw [Bridge.toCoreInstrs] at hc
    cases a : Bridge.toCoreInstr i <;> cases b : Bridge.toCoreInstrs is <;>
      simp [a, b, bind, Except.bind] at hc
    subst code
    obtain ⟨g, e⟩ := ih (fun j hj => ops _ (List.mem_cons_of_mem _ hj)) b
    have h := ops i (by simp)
    exact ⟨by simp [Frag.list, member h, g], OneFuncWriter.emits_instrs_cons (emit h a) e⟩

variable {F : Frame} {table : List Frame}

private def Ops (F : Frame) (table : List Frame) (c : Code) : Prop :=
  ∃ bb, ResolvesBodyC table.length F.slots.length c bb ∧ ∀ i ∈ bb, Op i

private theorem join {a b} (h : Ops F table a) (g : Ops F table b) : Ops F table (a ++ b) := by
  obtain ⟨_, hr, ha⟩ := h
  obtain ⟨_, gr, hb⟩ := g
  exact ⟨_, hr.append gr, fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)⟩

private theorem one {a b} (h : ResolvesBodyC table.length F.slots.length [a] [b]) (o : Op b) : Ops F table [a] :=
  ⟨_, h, by simpa using o⟩

private theorem bin {a b t o} (h : Ops F table a) (g : Ops F table b) : Ops F table (a ++ b ++ [.binOp (tnum t o)]) :=
  join (join h g) (one (.ofL (.binOp _ t o)) (.bin t o))

private theorem operands {t i c} (h : Expr F table t i c) : Ops F table c := by
  refine Expr.rec (motive_1 := fun _ _ c _ => Ops F table c) (motive_2 := fun _ _ c _ => Ops F table c)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t k _ _ _ hk
    exact one (.ofL (.localGet (List.getElem?_eq_some_iff.mp hk).1)) (.get k)
  · intro t b _ _ _ _
    exact one (.const (resolve_const_lcConst t b)) (.lit t b)
  · intros; apply bin <;> assumption
  · intros; apply bin <;> assumption
  · intro j _ _ _ _ _ _ _ hg _ ih
    exact join ih (one (.call (List.getElem?_eq_some_iff.mp hg).1) (.call j))
  · exact ⟨[], .ofL (.nil _), by simp⟩
  · intros; apply join <;> assumption

private theorem statements {is c} (h : Stmts F table is c) : Ops F table c := by
  induction h with
  | last hv => exact operands hv
  | @put t k i a is b x l hx hk hv _ ih =>
    exact join (join (operands hv) (one (.ofL (.localSet (List.getElem?_eq_some_iff.mp hk).1)) (.put k))) ih

theorem writer_expr {is c bb code} (h : Stmts F table is c) (hr : ResolvesBodyC table.length F.slots.length c bb)
    (hc : Bridge.toCoreInstrs bb = .ok code) :
    Frag.list bb = true ∧ Binary.Decode.Emits (Binary.expr bb) (expr code) := by
  obtain ⟨_, rs, ops⟩ := statements h
  cases hr.unique rs
  obtain ⟨g, e⟩ := sequence ops hc
  exact ⟨g, OneFuncWriter.emits_expr e⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Wire
