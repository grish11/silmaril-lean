module

public import Silmaril.SSA.PowersetSyntax.Blocks

/-!
# The two finite typing judgements

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-powerset.md` §§1 and 3.
See NOTICES/KrishnaswamiSSA. Both judgements have exactly the same
syntax-directed rules on the port's `LTm`. Only the structural rules
available after each such step differ.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax

open _root_.SSA

variable {S : Sig} {D : Language S} {Γ : Ctx S} {Δ : List D.Kind}
    {L : S.LTy} {P : S.CTy}

/-- The result `x` is bound only in the postcondition. Newest variables
come first, so the lists represent `u, α` and `u, α, x`. -/
structure Contract (D : Language S) (f : S.EOp) where
  ghost : D.Kind
  pre : Form D [ghost, .inl (S.esrc f)]
  post : Form D [.inl (S.etrg f), ghost, .inl (S.esrc f)]

abbrev Contracts (D : Language S) := (f : S.EOp) → Contract D f

variable {f : S.EOp}

def Contract.input (c : Contract D f) (u : Expr D Δ (.inl (S.esrc f)))
    (e : Expr D Δ c.ghost) : Form D Δ :=
  c.pre.sub (Sub.cons e (Sub.cons u Sub.nil))

def Contract.output (c : Contract D f) (u : Expr D Δ (.inl (S.esrc f)))
    (e : Expr D Δ c.ghost) : Form D (.inl (S.etrg f) :: Δ) :=
  c.post.sub (Sub.lift (Sub.cons e (Sub.cons u Sub.nil)))

/-- One instance of the instruction rule. Both the ghost and the
consumable frame are chosen *before* the result binder. -/
def OpStep (c : Contract D f) (v : Tm S .pure Γ (S.esrc f))
    (R : Relation D (S.etrg f :: Γ) L .reg) : Relation D Γ L .reg :=
  fun Δ ρ U Q => ∃ (e : Expr D Δ c.ghost) (F : Form D Δ),
    U = (c.input (ρ.value v) e).star F ∧
    R _ ρ.extend ((c.output (ρ.value v) e).star F.up) (Label.up Q)

/-- Structural rules available at each node. -/
abbrev Wrap (D : Language S) :=
  ∀ {Γ L P}, Relation D Γ L P → Relation D Γ L P

/-- Last syntax-directed inference, with structural rules `W` on its
premises. The current node has no structural step yet. -/
def Head (C : Contracts D) (W : Wrap D) : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Γ L P → Relation D Γ L P
  | _, _, _, .stoup => fun _ _ U Q => U = Q
  | _, _, _, .top => fun _ _ _ _ => True
  | _, _, _, .fst t => fun Δ ρ U Q => ∃ V, W (Head C W t) Δ ρ (Label.pair U V) Q
  | _, _, _, .snd t => fun Δ ρ U Q => ∃ V, W (Head C W t) Δ ρ (Label.pair V U) Q
  | _, _, _, .pair s t => fun Δ ρ U Q => ∃ V Y,
      U = Label.pair V Y ∧ W (Head C W s) Δ ρ V Q ∧ W (Head C W t) Δ ρ Y Q
  | _, _, _, .lam r => fun _ ρ U Q => W (Head C W r) _ ρ.extend (U .arg) (Label.up Q)
  | _, _, _, .fix s t => fun Δ ρ U Q => ∃ K,
      W (Head C W s) Δ ρ K Q ∧ W (Head C W t) Δ ρ U (Label.pair K U)
  | _, _, _, .slet s t => fun Δ ρ U Q => ∃ K, W (Head C W s) Δ ρ K Q ∧ W (Head C W t) Δ ρ U K
  | _, _, _, .app t v => fun Δ ρ U Q => ∃ K,
      W (Head C W t) Δ ρ K Q ∧ U = (K .arg).inst (ρ.value v)
  | _, _, _, .let_ v r => fun _ ρ U Q => W (Head C W r) _ ρ.extend
      (U.up.meet (.eq (.var .here) (ρ.value v).up)) (Label.up Q)
  | _, _, _, .letpair v r => fun _ ρ U Q => W (Head C W r) _ ρ.extend.extend
      (U.up.up.meet (.eq (ρ.value v).up.up (ρ.extend.extend.value (.pair (.var (.s .z)) (.var .z)))))
      (Label.up (Label.up Q))
  | _, _, _, .case v r s => fun _ ρ U Q =>
      W (Head C W r) _ ρ.extend (U.up.meet (.eq (ρ.value v).up (ρ.extend.value (.inl (.var .z))))) (Label.up Q) ∧
      W (Head C W s) _ ρ.extend (U.up.meet (.eq (ρ.value v).up (ρ.extend.value (.inr (.var .z))))) (Label.up Q)
  | _, _, _, .abort _ => fun _ _ _ _ => True
  | _, _, _, .op f v r => OpStep (C f) v (W (Head C W r))

/-- Finite typing by §§3.5–6, with unrestricted use of the structural rules. -/
abbrev Typing (A : Sequents D) (C : Contracts D) (t : LTm S Γ L P) :=
  Closure A (Head C (Closure A) t)

/-- Every syntax-directed inference is followed by at most one ordered
block. There is no standalone frame rule anywhere in the tree. -/
abbrev Normal (A : Sequents D) (C : Contracts D) (t : LTm S Γ L P) :=
  Block A (Head C (Block A) t)

end Silmaril.SSA.PowersetSyntax
