module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Regions

/-! # The standard heap discharges the motion hypotheses -/

public section

namespace SSA.ContextsComparison.Motion.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)

variable {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (thr 𝔸).parts Γ l}
  {Q : Assn (model 𝔸) Γ} {P : CAssn (thr 𝔸) Γ} {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}

private theorem grows {a : (asig 𝔸).Act} (nf : a.kind ≠ SEOp.free) {w w' : Heap 𝔸}
    {B : Finset 𝔸} {x : (asig 𝔸).R a} (s : (mach 𝔸).Step (Tree.op a) w B (Tree.ret x) w') :
    w.dom ⊆ w'.dom := by
  obtain ⟨O, b, st, mem, sub, da, dw, _⟩ := Machine.step_op_iff.1 s
  have ok := st ▸ Option.some_ne_none O
  obtain ⟨f, y⟩ := a
  cases f with
  | free => exact (nf rfl).elim
  | read =>
    obtain ⟨z, h⟩ := Std.read_ne_none ok
    rw [(Std.read_mem h st mem sub).2.2]
  | write =>
    obtain ⟨l, v⟩ := y
    rw [(Std.write_mem (Std.write_ne_none ok) st mem sub).2]
    exact Finset.subset_insert _ _
  | alloc =>
    rw [ActSig.supp_act] at da
    rw [(Std.alloc_mem st mem sub da dw).2.2.2]
    exact Finset.subset_insert _ _
  | ch =>
    obtain rfl := Option.some.inj ((Std.step_ch (𝔸 := 𝔸) y w).symm.trans st)
    rcases mem with e | e <;>
      exact (congrArg (fun z => z.2.dom) (Res.mk_empty_eq e.symm)).ge

/-- Each standard primitive other than free preserves or grows the
owned domain. In particular allocation and nondeterministic choice qualify. -/
theorem standard_noFree (a : (asig 𝔸).Act) (nf : a.kind ≠ SEOp.free) : NoFree (mach 𝔸) a := by
  intro h g w B x w' h' _ j s j'
  apply room_of_dom_subset
  have inc := grows nf s
  rw [Heap.join_dom j, Heap.join_dom j'] at inc
  intro k hk
  exact (Finset.mem_union.mp (inc (Finset.mem_union_left _ hk))).resolve_right
    (Finset.disjoint_left.mp j.1 hk)

private theorem standard_eq {s t : CTm T Γ l .reg} (ag : AgreeAt s t P)
    (hs : CValidReg L s P) (ht : CValidReg L t P) : TEqAt L s t P ∧ PoolEqAt s t P :=
  ⟨ag.teqAt Std.equivariant Std.noInvent Heap.w1 (locksPrecise_of_precise thr_precise) hs ht,
    ag.poolEqAt poolBridge_std Std.equivariant Std.noInvent Heap.w1 Std.localAct hs ht⟩

/-- Both equalities of the pinned standard model validate commute-havoc
for every primitive except free. There is no depth bound. -/
theorem standard_commute (nf : f ≠ .free) (e : Tm sig .pure Γ (spec f).G)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star ((spec f).preAt v e))).star .top))
    (r : CTm T (sig.etrg f :: Γ) l .reg)
    (hs : CValidReg L (CTm.havoc Q (.op f v r)) P)
    (ht : CValidReg L (.op f v (CTm.havoc Q.wk r)) P) :
    TEqAt L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r)) P ∧
    PoolEqAt (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r)) P := by
  apply standard_eq _ hs ht
  exact commute_region Heap.w1 Std.equivariant Std.noInvent (fun _ => Std.localAct _)
    (fun _ _ _ eq => step_nonempty _ eq) (fun _ => standard_noFree _ nf)
    (spec f) (specs_valid f) e hd pre r

/-- Both equalities validate havoc-past for all standard primitives,
including free. -/
theorem standard_past (e : Tm sig .pure Γ (spec f).G)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star ((spec f).preAt v e))).star .top))
    (r : CTm T (sig.etrg f :: Γ) l .reg)
    (hs : CValidReg L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) P)
    (ht : CValidReg L (.op f v (CTm.havoc Q.wk r)) P) :
    TEqAt L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r)) P ∧
    PoolEqAt (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r)) P := by
  apply standard_eq _ hs ht
  exact past_region Heap.w1 Std.w2 Std.equivariant Std.noInvent (fun _ => Std.localAct _)
    (fun _ _ _ eq => step_nonempty _ eq) (spec f) (specs_valid f) e hd pre r

end SSA.ContextsComparison.Motion.Proofs
