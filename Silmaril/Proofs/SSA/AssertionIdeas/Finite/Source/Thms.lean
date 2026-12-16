module

public import Silmaril.SSA.AssertionIdeas.Finite.Source.Defs

/-! # Correctness of the executable finite-state check on λ_lab -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Finite

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Finite
open Silmaril.SSA.AssertionPowerset _root_.SSA

variable {H : Type} {S : Sig} (M : Machine H S) {Γ : Ctx S} {A : S.Ty}

private theorem get_eq (x : Var Γ A) (γ : M.impl.ctx Γ) : M.get x γ = M.impl.var x γ := by
  induction x with
  | z => simp only [Machine.get, Interp.var]; rfl
  | s x ih => simp only [Machine.get, Interp.var, ih]; rfl

private theorem bindK {D X Y : Type} {c : D → Beh H X} {k : D × X → Beh H Y}
    {q : Query H X} {l : X → Query H Y} {d : D}
    (ok : Computes q (c d)) (next : ∀ x, Computes (l x) (k (d, x))) :
    Computes (bind q l) ((model H).bind c k d) :=
  ok.bind (e := fun x => k (d, x)) next

variable [Fintype H] {ε : Eff} {L : S.LTy} {K : S.CTy}

theorem query_correct (a : Tm S ε Γ A) (γ : M.impl.ctx Γ) :
    Computes (M.query a γ) (M.impl.interp a γ) := by
  induction a <;> simp only [Machine.query, Interp.interp]
  case var x => rw [get_eq]; exact computes_pure _
  case unit => exact computes_pure ()
  case pop p a ih => apply bindK (ih γ); intro x; exact computes_pure (M.pop p x)
  case eop f a ih => apply bindK (ih γ); intro x; exact computes_row (M.eop f x)
  case let_ a b ih jh => exact bindK (ih γ) fun x => jh (γ, x)
  case pair a b ih jh =>
    apply bindK (ih γ)
    intro x
    apply bindK
    · exact jh γ
    · intro y; exact computes_pure (x, y)
  case letpair a b ih jh => apply bindK (ih γ); intro x; exact jh ((γ, x.1), x.2)
  case inl a ih => apply bindK (ih γ); intro x; exact computes_pure (Sum.inl x)
  case inr a ih => apply bindK (ih γ); intro x; exact computes_pure (Sum.inr x)
  case case a b c ih jh kh =>
    apply bindK (ih γ)
    rintro (x | y)
    · exact jh (γ, x)
    · exact kh (γ, y)
  case abort a ih => apply bindK (ih γ); exact fun x => x.elim
  case iter A B a b ih jh =>
    apply bindK (ih γ)
    intro x
    let _ := M.values A
    change Computes _ ((contMonad H).iter (M.impl.interp b) (γ, x))
    erw [iter_eq_dagger (H := H) (Y := M.impl.ty B) (M.impl.interp b) γ x]
    exact computes_loop (fun y => jh (γ, y)) x

/-- The stoup is the return type of D. By `Interp.interp_D` this
is the original label or region interpretation. -/
theorem compare_iff [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K)
    (p : M.impl.ctx (K.ext Γ) → H → Bool) (q : M.impl.ctx (K.ext Γ) → M.impl.lty L × H → Bool) :
    M.compare r t p q = true ↔ ∀ γ, Equation {h | p γ h = true}
      (M.impl.interp r.D γ) (M.impl.interp t.D γ) (fun y => {h | q γ (y, h) = true}) := by
  let _ := M.values L.erase
  simp only [Machine.compare, decide_eq_true_eq]
  exact forall_congr' fun γ => check_iff _ _ (query_correct M r.D γ) (query_correct M t.D γ)

/-- Untyped equivalence of every region and label in the given
finite interpretation, including equally faulting terms. -/
theorem equates_iff [DecidableEq H] [DecidableEq (M.impl.lty L)] (r t : LTm S Γ L K) :
    M.equates r t = true ↔ M.impl.interpL r = M.impl.interpL t := by
  let _ := M.values L.erase
  let _ := M.inputs (K.ext Γ)
  have test : M.equates r t = true ↔ M.impl.interp r.D = M.impl.interp t.D := by
    rw [Machine.equates, decide_eq_true_eq]
    exact (forall_congr' fun γ => same_iff (query_correct M r.D γ) (query_correct M t.D γ)).trans
      ⟨fun h => funext h, fun e => congrFun e⟩
  rw [test, ← M.impl.interp_D r, ← M.impl.interp_D t]
  cases K <;> rfl

end Silmaril.Proofs.SSA.AssertionIdeas.Finite
