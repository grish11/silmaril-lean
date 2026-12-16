module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Interpretation

/-!
# Substitution that preserves ANF and strict form

Replace variables by ordinary SSA atoms only. The local blocks share
the outer substitution, lifted once under each block parameter.
-/

@[expose] public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect}

/-- Lift through the binder telescope in declaration order. -/
def AtomSubst.extend {Γ Ξ : Ctx S} (σ : AtomSubst d Γ Ξ) :
    (Δ : Ctx S) → AtomSubst d (SSA.Ord.ext Γ Δ) (SSA.Ord.ext Ξ Δ)
  | [] => σ
  | _ :: Δ => σ.lift.extend Δ

/-- Reconstruct the original value after destructuring, shifting older
variables past the *whole* telescope. -/
def AtomSubst.repack {Γ : Ctx S} {n : Nat} (f : Form d n) (X : Fin n → S.Ty) :
    AtomSubst d (product.fold X :: Γ) (SSA.Ord.ext Γ (bindings X))
  | _, .z => .tuple f X (fun i => .var (field X i))
  | _, .s z => .var (SSA.Ord.Var.extL z)

def AnfTree.subst {Γ Ξ L : Ctx S} (σ : AtomSubst d Γ Ξ) : AnfTree d S Γ L → AnfTree d S Ξ L
  | .br x v => .br x (v.subst σ)
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .pop p v t => .pop p (v.subst σ) (t.subst σ.lift)
  | .eop e v t => .eop e (v.subst σ) (t.subst σ.lift)
  | .abort v t => .abort (v.subst σ) (t.subst σ.lift)
  | .unpack f X v t => .unpack f X (v.subst σ) (t.subst (σ.extend (bindings X)))
  | .cases f X v k => .cases f X (v.subst σ) (fun i => (k i).subst σ.lift)
  | .wh N t W => .wh N (t.subst σ) fun _ x => (W x).subst σ.lift

def StrictTree.subst {Γ Ξ L : Ctx S} (σ : AtomSubst d Γ Ξ) : StrictTree d S Γ L → StrictTree d S Ξ L
  | .tmr N τ W => .tmr N (τ.subst σ) fun _ x => (W x).subst σ.lift
  | .let_ v t => .let_ (v.subst σ) (t.subst σ.lift)
  | .pop p v t => .pop p (v.subst σ) (t.subst σ.lift)
  | .eop e v t => .eop e (v.subst σ) (t.subst σ.lift)
  | .unpack f X v t => .unpack f X (v.subst σ) (t.subst (σ.extend (bindings X)))

end SSA.Indexed
