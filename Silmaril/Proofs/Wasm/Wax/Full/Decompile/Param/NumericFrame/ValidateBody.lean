module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Grammar
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms

@[expose] public section

/-! Type the resolved instructions in the WAX validator. Arguments extend the stack in signature
order and each assignment updates the initialization array. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody (Frame)

abbrev Bin := List Target.BInstr

def Flat (bb : Bin) : Prop := ∀ i ∈ bb, fragF2 i = true ∧ Target.exprProposals [i] = []

private theorem Flat.append {a b} (h : Flat a) (g : Flat b) : Flat (a ++ b) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (h i) (g i)

private theorem singleton {i} (h : fragF2 i = true) (g : Target.exprProposals [i] = []) :
    Flat [i] := by simpa [Flat] using And.intro h g

theorem Flat.fragment : ∀ {bb : Bin}, Flat bb → fragF2T bb = true
  | [], _ => rfl
  | [i], h => by simp [fragF2T, (h i (by simp)).1]
  | i :: j :: bs, h => by
    simp only [fragF2T, (h i (by simp)).1, Bool.true_and]
    exact Flat.fragment (fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem Flat.proposals {bb : Bin} (h : Flat bb) : Target.exprProposals bb = [] := by
  induction bb with
  | nil => rfl
  | cons i is ih =>
    have e := (h i (by simp)).2
    have g := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [Target.exprProposals, Target.preorderList, List.append_nil] at e g ⊢
    rw [List.flatMap_append, e, g]; rfl

structure BSlots (F : Frame) (table : List Frame) (C : Ctx) : Prop where
  slot : ∀ (k : Nat) t, F.slots[k]? = some t → C.locals[k]? = some (bval t)
  target : ∀ (j : Nat) G, table[j]? = some G →
    C.funcSig? j = some ((G.params G.result).map bval, [bval G.result])

variable {F : Frame} {table : List Frame} {C : Ctx}

private def Typed (F : Frame) (table : List Frame) (code : Code) (P : Bin → Prop) : Prop :=
  ∃ bb, ResolvesBodyC table.length F.slots.length code bb ∧ Flat bb ∧ P bb

private theorem bin {t o a b} (ha : Typed F table a (Pushes C (bval t)))
    (hb : Typed F table b (Pushes C (bval t))) :
    Typed F table (a ++ b ++ [.binOp (tnum t o)]) (Pushes C (bval t)) := by
  obtain ⟨_, ra, fa, pa⟩ := ha
  obtain ⟨_, rb, fb, pb⟩ := hb
  have hp : plainType? C (.binOp (tnum t o)) = some ([bval t, bval t], [bval t]) := by
    cases t <;> cases o <;> rfl
  exact ⟨_, (ra.append rb).append (.ofL (.binOp _ t o)), (fa.append fb).append (singleton rfl rfl),
    pushes_op2 pa pb (fun ι => InstrT.plain (ι := ι) (by cases t <;> rfl) hp) rfl⟩

private def PushList (C : Ctx) (ts : List Wasm.IntType) (bb : Bin) : Prop :=
  ∀ ι pre, SeqB C ι bb pre (pre ++ (ts.map bval).map .val) ι

private theorem typed {t i code} (ctx : BSlots F table C) (h : Expr F table t i code) :
    Typed F table code (Pushes C (bval t)) := by
  refine Expr.rec (motive_1 := fun t _ c _ => Typed F table c (Pushes C (bval t)))
    (motive_2 := fun ts _ c _ => Typed F table c (PushList C ts))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t k _ _ _ hk
    exact ⟨_, .ofL (.localGet (List.getElem?_eq_some_iff.mp hk).1), singleton rfl rfl,
      pushes_localGet (ctx.slot _ _ hk) (by cases t <;> rfl)⟩
  · intro t b _ _ _ _
    have hp : plainType? C (.const (lcConst t b)) = some ([], [bval t]) := by cases t <;> rfl
    exact ⟨_, .const (resolve_const_lcConst t b), singleton rfl rfl,
      pushes_instr (fun ι => InstrT.plain (ι := ι) rfl hp) rfl⟩
  · intros; apply bin <;> assumption
  · intros; apply bin <;> assumption
  · intro j G is code f l r hf hg hs ih
    obtain ⟨_, hr, flat, p⟩ := ih
    refine ⟨_, hr.append (.call (List.getElem?_eq_some_iff.mp hg).1), flat.append (singleton rfl rfl), fun ι pre => ?_⟩
    have hc : plainType? C (.call j) = some ((G.params G.result).map bval, [bval G.result]) := ctx.target j G hg
    exact seqB_append (p ι pre) (seqB_instr (InstrT.plain rfl hc) rfl pre)
  · exact ⟨[], .ofL (.nil _), by simp [Flat], fun _ _ => by simp; exact .nil⟩
  · intro t ts i is a b _ _ ha hb
    obtain ⟨_, ra, fa, pa⟩ := ha
    obtain ⟨_, rb, fb, pb⟩ := hb
    refine ⟨_, ra.append rb, fa.append fb, fun ι pre => ?_⟩
    have he := seqB_append (pa ι pre) (pb ι (pre ++ [.val (bval t)]))
    simpa using he

private theorem typed_stmts {is code} (ctx : BSlots F table C) (h : Stmts F table is code) :
    Typed F table code (fun bb => ∀ ι, ∃ j, SeqB C ι bb [] [.val (bval F.result)] j) := by
  induction h with
  | last hv =>
    obtain ⟨_, r, f, p⟩ := typed ctx hv
    exact ⟨_, r, f, fun ι => ⟨ι, p ι []⟩⟩
  | @put t k i a is b x l hx hk hv _ ih =>
    obtain ⟨_, ra, fa, pa⟩ := typed ctx hv
    obtain ⟨_, rb, fb, pb⟩ := ih
    refine ⟨_, (ra.append (.ofL (.localSet (List.getElem?_eq_some_iff.mp hk).1))).append rb,
      (fa.append (singleton rfl rfl)).append fb, fun ι => ?_⟩
    obtain ⟨j, hj⟩ := pb (ι.setIfInBounds k true)
    exact ⟨j, seqB_append (seqB_append (pa ι []) (seqB_localSet (ctx.slot _ _ hk) ι [])) hj⟩

theorem body_valid {is code bb} (ctx : BSlots F table C) (ret : C.returns = [bval F.result])
    (h : Stmts F table is code) (r : ResolvesBodyC table.length F.slots.length code bb) (n : Nat) :
    Flat bb ∧ BodyB C n bb := by
  have ctx' : BSlots F table { C with labels := [C.returns] } := ⟨ctx.slot, ctx.target⟩
  obtain ⟨_, rs, f, p⟩ := typed_stmts ctx' h
  cases r.unique rs
  obtain ⟨j, hj⟩ := p (Array.ofFn (n := C.locals.size) (·.1 < n))
  refine ⟨f, j, .intro hj ?_⟩
  rw [ret]
  exact ⟨Or.inl rfl, trivial⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame
