module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Norm.Defs

/-! # Normalizing mixed syntax into keyed trees: symbolic generator test keys

`KTree.knorm d σ` is `BTree.norm` with **symbolic values** that include pure
generator applications (`Free`): the assignment `σ : FAssign Γ Δ` gives each slot
of `Γ` a symbolic value over `Δ`, so a slot bound to `g(a)` denotes the
generator's result, and a test of it produces the **symbolic key** `g(a)`.

**Recognized computations** (`isCompK`): variables and unit; `g(M)`,
`test(M)`, `r_p(M)`, `(M, N)`, `inl M` and `inr M` whose operands or components
are recognized computations; and `let`, `let₂` and `case` built from recognized
computations. `normKK` sequences one with a continuation, in continuation-
passing style, **left to right and each effect once**: an operand (or the left,
then the right component) is normalized first, and the continuation receives
its symbolic value (`Free`), at a renaming into the context after its effects.
Then:
- `g(v)` continues with the generator's symbolic result (`genValue`, one
  `Free.app` leaf projection per atom leaf of the result; an atom result is the
  single application node);
- `test(v)` is the `KTree` test node **keyed by the symbolic atom `v`** (for
  instance `g(x)` for the reply `x` of an earlier request);
- `r_p(v)` is the request node on the symbolic operand `v`, continuing at each
  reply shape with the shape's value over its fresh atoms;
- pairs and injections continue with the pair or injection of the values.

`isFreeV` is the effect-free part (variables, unit, pairs, injections and
generator applications): substituting it for variables keeps the fragment.

`FragK t` is the syntactic fragment: every subterm that becomes a leaf is
test-free. It is a predicate on the term only.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "KT" => KTree G gsrc gtrg K P src trg a₀

/-! ## Symbolic generator results -/

theorem pty_prod : ∀ T : PTy α, ProdTy T.ty
  | .atom _ => True.intro
  | .unit => True.intro
  | .pair A B => ⟨pty_prod A, pty_prod B⟩

/-- A symbolic value of a product tree from its atom leaves. -/
def tupleFree {n : Nat} {Δ : BoundCtx (Ty α) n} : (T : PTy α) →
    ((a : α) → LeafPath T.ty a → Free Σ' false Δ (.base a)) → Free Σ' false Δ T.ty
  | .atom a, leaf => leaf a (.here a)
  | .unit, _ => .unit
  | .pair A B, leaf => .pair (tupleFree A (fun a p => leaf a (.fst p)))
      (tupleFree B (fun a p => leaf a (.snd p)))

/-- The symbolic result of a pure generator: one application node per atom
leaf of its result tree. -/
def genValue {n : Nat} {Δ : BoundCtx (Ty α) n} (g : G) (x : Free Σ' false Δ (gsrc g)) :
    Free Σ' false Δ (gtrg g).ty :=
  tupleFree (gtrg g) (fun a p => .app (PrSig.gen g : Σ') rfl (pty_prod (gtrg g)) a p x)

/-! ## The syntax fragment -/

/-- Free-value syntax: value syntax and pure generator applications to it. -/
def isFreeV : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .bv _ => true
  | _, .unit => true
  | _, .pair a b => isFreeV a && isFreeV b
  | _, .inl a => isFreeV a
  | _, .inr b => isFreeV b
  | _, .op (.gen _) a => isFreeV a
  | _, .op (.prim _ _) _ => false
  | _, .fv _ => false
  | _, .let₁ _ _ => false
  | _, .let₂ _ _ => false
  | _, .case _ _ _ => false
  | _, .abort _ => false

/-- **Recognized computations**: variables and unit; generator applications,
tests, effectful primitives, pairs and injections whose operands or components
are recognized computations (evaluated left to right); and `let`, `let₂` and
`case` built from recognized computations. -/
def isCompK : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .bv _ => true
  | _, .unit => true
  | _, .pair a b => isCompK a && isCompK b
  | _, .inl a => isCompK a
  | _, .inr b => isCompK b
  | _, .op _ v => isCompK v
  | _, .let₁ a b => isCompK a && isCompK b
  | _, .let₂ e c => isCompK e && isCompK c
  | _, .case e l r => isCompK e && (isCompK l && isCompK r)
  | _, .fv _ => false
  | _, .abort _ => false

/-- **The fragment**: recognized computations may be bound, unpacked and cased
on; every other subterm is test-free. -/
def FragK : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .let₁ a b => if isCompK a then FragK b else TFree a ∧ TFree b
  | _, .let₂ e c => if isCompK e then FragK c else TFree e ∧ TFree c
  | _, .case e l r => if isCompK e then FragK l ∧ FragK r else TFree e ∧ TFree l ∧ TFree r
  | n, .fv x => TFree (.fv x : Tm Empty Σ' n)
  | n, .bv i => TFree (.bv i : Tm Empty Σ' n)
  | _, .op f a => TFree (.op f a)
  | n, .unit => TFree (.unit : Tm Empty Σ' n)
  | _, .pair a b => TFree (.pair a b)
  | _, .inl a => TFree (.inl a)
  | _, .inr b => TFree (.inr b)
  | _, .abort a => TFree (.abort a)

/-! ## Symbolic assignments -/

/-- A symbolic value, generator applications included, for every slot of `Γ`. -/
abbrev FAssign (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ Bool] {n m : Nat} (Γ : BoundCtx (Ty α) n)
    (Δ : BoundCtx (Ty α) m) :=
  (i : Fin n) → Free Φ false Δ (Γ.get i)

namespace FAssign

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

def terms (σ : FAssign Σ' Γ Δ) : Fin n → Tm Empty Σ' m := fun i => (σ i).term

def snoc {A : Ty α} (σ : FAssign Σ' Γ Δ) (v : Free Σ' false Δ A) :
    FAssign Σ' (Γ.snoc A) Δ :=
  Fin.cases v σ

def rename {k : Nat} {Δ' : BoundCtx (Ty α) k} (σ : FAssign Σ' Γ Δ)
    (ρ : BoundCtx.Renaming Δ Δ') : FAssign Σ' Γ Δ' :=
  fun i => (σ i).rename ρ

/-- The variables of an atomic context. -/
def ofAtomic (hΓ : Atomic Γ) : FAssign Σ' Γ Γ :=
  fun i => Free.ofSymbol (atomAssign hΓ i)

end FAssign

/-! ## The normalizer -/

/-- The leaf of a term: substituted, with its substituted derivation. -/
def knormLeaf {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m} {t : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A) (σ : FAssign Σ' Γ Δ) : KT Δ A :=
  .leaf (substDer d σ.terms (fun i => (σ i).derivation))

/-- **Sequence a recognized computation with a continuation**, into a keyed
tree. -/
def normKK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {X : Ty α} →
    Derivation Σ' Γ₀ Γ t X → isCompK t = true → {m : Nat} → {Δ : BoundCtx (Ty α) m} →
    FAssign Σ' Γ Δ → {A : Ty α} →
    ({m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → BoundCtx.Renaming Δ Δ' → Free Σ' false Δ' X →
      KT Δ' A) → KT Δ A
  | _, _, _, _, .bv, _, _, Δ, σ, _, k => k (.id Δ) (σ _)
  | _, _, _, _, .unit, _, _, Δ, _, _, k => k (.id Δ) .unit
  | _, _, _, _, .pair da db, h, _, _, σ, _, k =>
    normKK da (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ x =>
      normKK db (Bool.and_eq_true _ _ ▸ h).2 (FAssign.rename σ ρ) (fun ρ' y =>
        k (ρ.comp ρ') (.pair (x.rename ρ') y)))
  | _, _, _, _, .inl da, h, _, _, σ, _, k => normKK da h σ (fun ρ x => k ρ (.inl x))
  | _, _, _, _, .inr db, h, _, _, σ, _, k => normKK db h σ (fun ρ y => k ρ (.inr y))
  | _, _, _, _, .op (f := .gen g) da, h, _, _, σ, _, k =>
    normKK da h σ (fun ρ x => k ρ (genValue g x))
  | _, _, _, _, .op (f := .prim (.inr ()) ()) dv, h, _, _, σ, _, k =>
    normKK dv h σ (fun ρ x => .test x (k ρ (.inl .unit)) (k ρ (.inr .unit)))
  | _, _, _, _, .op (f := .prim (.inl kk) p) dv, h, _, _, σ, _, k =>
    normKK dv h σ (fun {_} {Δ'} ρ x =>
      .req kk p x (fun s => k (ρ.comp (s.weaken Δ')) (Free.ofSymbol (s.symbol Δ'))))
  | _, _, _, _, .let₁ da db, h, _, _, σ, _, k =>
    normKK da (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      normKK db (Bool.and_eq_true _ _ ▸ h).2 (FAssign.snoc (FAssign.rename σ ρ) v)
        (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .let₂ de dc, h, _, _, σ, _, k =>
    normKK de (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      match v with
      | .pair x y => normKK dc (Bool.and_eq_true _ _ ▸ h).2
          (FAssign.snoc (FAssign.snoc (FAssign.rename σ ρ) x) y) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .case de dl dr, h, _, _, σ, _, k =>
    normKK de (Bool.and_eq_true _ _ ▸ h).1 σ (fun ρ v =>
      match v with
      | .inl x => normKK dl (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h).2).1
          (FAssign.snoc (FAssign.rename σ ρ) x) (fun ρ' w => k (ρ.comp ρ') w)
      | .inr y => normKK dr (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ h).2).2
          (FAssign.snoc (FAssign.rename σ ρ) y) (fun ρ' w => k (ρ.comp ρ') w))
  | _, _, _, _, .fv _, h, _, _, _, _, _ => nomatch h
  | _, _, _, _, .abort _, h, _, _, _, _, _ => nomatch h

/-- **The keyed normalizer.** -/
def KTree.knorm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {A : Ty α} →
    Derivation Σ' Γ₀ Γ t A → {m : Nat} → {Δ : BoundCtx (Ty α) m} → FAssign Σ' Γ Δ →
    KT Δ A
  | _, _, _, _, .let₁ (a := a) da db, _, _, σ =>
    if h : isCompK a then
      normKK da h σ (fun ρ v => KTree.knorm db (FAssign.snoc (FAssign.rename σ ρ) v))
    else knormLeaf (.let₁ da db) σ
  | _, _, _, _, .let₂ (a := e) de dc, _, _, σ =>
    if h : isCompK e then
      normKK de h σ (fun ρ v =>
        match v with
        | .pair x y => KTree.knorm dc (FAssign.snoc (FAssign.snoc (FAssign.rename σ ρ) x) y))
    else knormLeaf (.let₂ de dc) σ
  | _, _, _, _, .case (e := e) de dl dr, _, _, σ =>
    if h : isCompK e then
      normKK de h σ (fun ρ v =>
        match v with
        | .inl x => KTree.knorm dl (FAssign.snoc (FAssign.rename σ ρ) x)
        | .inr y => KTree.knorm dr (FAssign.snoc (FAssign.rename σ ρ) y))
    else knormLeaf (.case de dl dr) σ
  | _, _, _, _, d@(.fv _), _, _, σ => knormLeaf d σ
  | _, _, _, _, .bv, _, _, σ => knormLeaf .bv σ
  | _, _, _, _, .op da, _, _, σ => knormLeaf (.op da) σ
  | _, _, _, _, .unit, _, _, σ => knormLeaf .unit σ
  | _, _, _, _, .pair da db, _, _, σ => knormLeaf (.pair da db) σ
  | _, _, _, _, .inl (B := B) da, _, _, σ => knormLeaf (.inl (B := B) da) σ
  | _, _, _, _, .inr (A := A) db, _, _, σ => knormLeaf (.inr (A := A) db) σ
  | _, _, _, _, .abort (C := C) da, _, _, σ => knormLeaf (.abort (C := C) da) σ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
