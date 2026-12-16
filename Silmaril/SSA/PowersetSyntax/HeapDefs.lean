module

public import Silmaril.SSA.PowersetSyntax.Thms
public import Silmaril.SSA.AssertionPowerset.HeapTheory.Thms

/-!
# Krishnaswami's four heap contracts as finite formulas

The language has no extra sorts, logical functions or atoms. Interpret
its formulas by sets of the same finite heaps as in `HeapTheory`.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetSyntax.Heaps

open _root_.SSA AssertionPowerset.HeapTheory

variable (B : Data)

abbrev lang : Language B.sig where
  Extra := Empty
  loc := .base B.loc
  val := .base B.val
  Func := fun _ _ => Empty
  Atom := fun _ => Empty

variable {Δ : List (lang B).Kind}

/-- The wildcard cell binds a value, not a location. -/
def owns (l : Expr (lang B) Δ (.inl (.base B.loc))) : Form (lang B) Δ :=
  (Form.cell l.up (.var .here)).ex

/-- Apply a pure projection to the logical expression for a write argument. -/
def project {A T : B.sig.Ty} (p : Tm B.sig .pure [A] T)
    (z : Expr (lang B) Δ (.inl A)) : Expr (lang B) Δ (.inl T) :=
  .pure p fun x => match x with
    | .z => z
    | .s y => nomatch y

def contracts : Contracts (lang B)
  | .read =>
    { ghost := .inl (.base B.val)
      pre := .cell (.var (.next .here)) (.var .here)
      post := (Form.eq (.var .here) (.var (.next .here))).meet
        (.cell (.var (.next (.next .here))) (.var (.next .here))) }
  | .write =>
    { ghost := .inl .unit
      pre := owns B (project B (.letpair (.var .z) (.var (.s .z))) (.var (.next .here)))
      post := .cell
        (project B (.letpair (.var .z) (.var (.s .z))) (.var (.next (.next .here))))
        (project B (.letpair (.var .z) (.var .z)) (.var (.next (.next .here)))) }
  | .alloc =>
    { ghost := .inl .unit
      pre := .emp
      post := .cell (.var .here) (.var (.next (.next .here))) }
  | .free =>
    { ghost := .inl .unit
      pre := owns B (.var (.next .here))
      post := .emp }

/-- Read the address in the context and jump with the returned value. -/
def readJump : Reg B.sig [.base B.loc] (.arr (.base B.val)) :=
  .op .read (.var .z) (.app .stoup (.var .z))

abbrev params : List (lang B).Kind := [.inl (.base B.loc)]
def names : Names (lang B) [.base B.loc] (params B) :=
  Names.extend ⟨fun x => nomatch x⟩

def owned : Form (lang B) (params B) := owns B (.var .here)
def padded : Form (lang B) (params B) := (Form.exZero _ _).join (owned B)

variable [DecidableEq B.Loc]

/-- Each logical sort is a data type of the original value model. -/
abbrev Carrier : (lang B).Kind → Type
  | .inl A => B.spec.impl.ty A
  | .inr e => nomatch e

abbrev Env (Δ : List (lang B).Kind) := ∀ {a}, Slot Δ a → Carrier B a

def Env.nil : Env B [] := fun x => nomatch x

def Env.cons {a : (lang B).Kind} (x : Carrier B a) (γ : Env B Δ) : Env B (a :: Δ)
  | _, .here => x
  | _, .next y => γ y

def dataEnv : {Γ : Ctx B.sig} → (∀ {A}, Var Γ A → B.spec.impl.ty A) → B.spec.Env Γ
  | [], _ => .unit
  | _ :: _, args => (dataEnv (fun x => args (.s x)), args .z)

noncomputable def eval (γ : Env B Δ) : {a : (lang B).Kind} → Expr (lang B) Δ a → Carrier B a
  | _, .var x => γ x
  | _, .value v args => B.spec.interp.interpP v (dataEnv B fun x => eval γ (args x))
  | _, .call f _ => nomatch f

/-- Fixed interpretation from §§6.1–3. Valid entailment in this model
is never used as a constructor of bare entailment. -/
noncomputable def denote {Δ : List (lang B).Kind} (γ : Env B Δ) : Form (lang B) Δ → Set B.State
  | .bot => ∅
  | .top => Set.univ
  | .emp => {AssertionPowerset.Heap.empty}
  | .cell l v => {AssertionPowerset.Heap.cell (eval B γ l) (eval B γ v)}
  | .eq e f => {_h | eval B γ e = eval B γ f}
  | .atom p _ => nomatch p
  | .bin .and U V => denote γ U ∩ denote γ V
  | .bin .or U V => denote γ U ∪ denote γ V
  | .bin .imp U V => {h | h ∈ denote γ U → h ∈ denote γ V}
  | .bin .star U V => SepAlg.star (denote γ U) (denote γ V)
  | .bin .wand U V => AssertionPowerset.wand (denote γ U) (denote γ V)
  | .bind .ex U => ⋃ x, denote (Env.cons B x γ) U
  | .bind .all U => ⋂ x, denote (Env.cons B x γ) U

/-- The oracle on *formulas* for this fixed interpretation. It does
not enlarge the grammar to include every semantic predicate. -/
def oracle : Sequents (lang B) := fun U V => ∀ γ, denote B γ U ⊆ denote B γ V

/-- Store predicate for the example in the existing powerset model. -/
noncomputable def input (U : Form (lang B) (params B)) : B.spec.Refine [.base B.loc] .reg :=
  fun γ _ => denote B (Env.cons B γ.2 (Env.nil B)) U

/-- Ghosts of the concrete contracts agree with the designated data sorts. -/
def ghostEquiv (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f)) :
    Carrier B (contracts B f).ghost ≃ (B.spec.contract f u).Ghost := by
  cases f <;> exact Equiv.refl _

def contractEnv (f : B.sig.EOp) (u : B.spec.impl.ty (B.sig.esrc f))
    (e : Carrier B (contracts B f).ghost) : Env B [(contracts B f).ghost, .inl (B.sig.esrc f)] :=
  Env.cons B e (Env.cons B u (Env.nil B))

end Silmaril.SSA.PowersetSyntax.Heaps
