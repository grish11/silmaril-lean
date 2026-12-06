module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.BTree.Ctx.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs

/-! # Normalizing a mixed syntax fragment into `BTree`s

`BTree.norm d σ` reads a typed term `t` (with derivation `d` over `Γ`) as a
`BTree` over a context `Δ`, under an assignment `σ` of **symbolic values** over
`Δ` to the slots of `Γ` (`Assignment Γ Δ`). It recurses on the derivation:

- `let x = v in b`, where `v` is **value syntax** (`isValue`: variables, unit,
  pairs, injections): `v` is evaluated to a symbolic value under `σ`
  (`evalValue`) and bound in `σ`. In particular an **alias** `let z = a in …`
  makes `z` denote the slot of `a`;
- `let (x, y) = v in c` and `case v of inl x => l | inr y => r` with `v` value
  syntax: the symbolic value of `v` is a pair, resp. an injection, and the
  normalizer continues with its components, resp. the selected branch;
- `case test(v) of inl _ => l | inr _ => r` with `v` value syntax: the symbolic
  value of `v` is an atom slot `j` of the test sort, and the tree is the test
  node on `j` (`testView`);
- `let x = r_p(v) in b` for an effectful primitive with value-syntax operand
  `v`: the tree is a request node whose continuation at every reply shape `s`
  normalizes `b` with `x` bound to the value of `s` over its fresh atom slots
  (`reqView`, `openAssign`);
- anything else becomes a leaf: the substituted term with its substituted
  derivation (`substDer`).

`Frag t` is the **syntactic fragment**: every subterm that becomes a leaf is
test-free. It is a predicate on the term only, defined by the same case split
on the syntax (`isValue`, `reqOperand`, `testOperand`); it mentions no tree.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open PreProd (PrSig PTy)

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "BT" => BTree G gsrc gtrg K P src trg a₀

/-! ## The syntax fragment -/

/-- Value syntax: variables, unit, pairs and injections. -/
def isValue : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .bv _ => true
  | _, .unit => true
  | _, .pair a b => isValue a && isValue b
  | _, .inl a => isValue a
  | _, .inr b => isValue b
  | _, .fv _ => false
  | _, .op _ _ => false
  | _, .let₁ _ _ => false
  | _, .let₂ _ _ => false
  | _, .case _ _ _ => false
  | _, .abort _ => false

/-- An effectful primitive applied to value syntax. -/
def reqOperand : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .op (.prim (.inl _) _) v => isValue v
  | _, _ => false

/-- The test applied to value syntax. -/
def testOperand : {n : Nat} → Tm Empty Σ' n → Bool
  | _, .op (.prim (.inr _) _) v => isValue v
  | _, _ => false

/-- **The fragment**: values may be bound, unpacked and cased on, requests may
be made on values, and tests may be applied to values; every other subterm is
test-free. -/
def Frag : {n : Nat} → Tm Empty Σ' n → Prop
  | _, .let₁ a b => if isValue a || reqOperand a then Frag b else TFree a ∧ TFree b
  | _, .let₂ e c => if isValue e then Frag c else TFree e ∧ TFree c
  | _, .case e l r =>
    if isValue e || testOperand e then Frag l ∧ Frag r else TFree e ∧ TFree l ∧ TFree r
  | n, .fv x => TFree (.fv x : Tm Empty Σ' n)
  | n, .bv i => TFree (.bv i : Tm Empty Σ' n)
  | _, .op f a => TFree (.op f a)
  | n, .unit => TFree (.unit : Tm Empty Σ' n)
  | _, .pair a b => TFree (.pair a b)
  | _, .inl a => TFree (.inl a)
  | _, .inr b => TFree (.inr b)
  | _, .abort a => TFree (.abort a)

/-! ## Symbolic evaluation and substitution -/

section Eval

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

/-- Evaluate value syntax under symbolic values for its variables. -/
def evalValue (σ : Assignment Γ Δ) : {v : Tm Empty Σ' n} → {C : Ty α} →
    Derivation Σ' Γ₀ Γ v C → isValue v = true → Symbol Δ C
  | _, _, .bv, _ => σ _
  | _, _, .unit, _ => .unit
  | _, _, .pair da db, h => .pair (evalValue σ da (Bool.and_eq_true _ _ ▸ h).1)
      (evalValue σ db (Bool.and_eq_true _ _ ▸ h).2)
  | _, _, .inl da, h => .inl (evalValue σ da h)
  | _, _, .inr db, h => .inr (evalValue σ db h)
  | _, _, .fv _, h => nomatch h
  | _, _, .op _, h => nomatch h
  | _, _, .let₁ _ _, h => nomatch h
  | _, _, .let₂ _ _, h => nomatch h
  | _, _, .case _ _ _, h => nomatch h
  | _, _, .abort _, h => nomatch h

end Eval

/-- Substitute typed terms into a derivation. -/
def substDer : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Δ : BoundCtx (Ty α) m} →
    {t : Tm Empty Σ' n} → {A : Ty α} → Derivation Σ' Γ₀ Γ t A → (θ : Fin n → Tm Empty Σ' m) →
    ((i : Fin n) → Derivation Σ' Γ₀ Δ (θ i) (Γ.get i)) → Derivation Σ' Γ₀ Δ (t.bsubst θ) A
  | _, _, _, _, _, _, .fv h, _, _ => .fv h
  | _, _, _, _, _, _, .bv (ι := i), _, hθ => hθ i
  | _, _, _, _, _, _, .op da, θ, hθ => .op (substDer da θ hθ)
  | _, _, _, Δ, _, _, .let₁ (A := X) da db, θ, hθ => .let₁ (substDer da θ hθ)
      (substDer db (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc X))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ X))))
  | _, _, _, _, _, _, .unit, _, _ => .unit
  | _, _, _, _, _, _, .pair da db, θ, hθ => .pair (substDer da θ hθ) (substDer db θ hθ)
  | _, _, _, Δ, _, _, .let₂ (A := X) (B := Y) da dc, θ, hθ => .let₂ (substDer da θ hθ)
      (substDer dc (Tm.upSub (Tm.upSub θ)) (Fin.cases (.bv (ι := 0) (β := (Δ.snoc X).snoc Y))
        (Fin.cases (.bv (ι := 1) (β := (Δ.snoc X).snoc Y)) (fun i =>
          ((hθ i).rename (BoundCtx.Renaming.succ Δ X)).rename
            (BoundCtx.Renaming.succ (Δ.snoc X) Y)))))
  | _, _, _, _, _, _, .inl da, θ, hθ => .inl (substDer da θ hθ)
  | _, _, _, _, _, _, .inr db, θ, hθ => .inr (substDer db θ hθ)
  | _, _, _, Δ, _, _, .case (A := X) (B := Y) de dl dr, θ, hθ => .case (substDer de θ hθ)
      (substDer dl (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc X))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ X))))
      (substDer dr (Tm.upSub θ) (Fin.cases (.bv (ι := 0) (β := Δ.snoc Y))
        (fun i => (hθ i).rename (BoundCtx.Renaming.succ Δ Y))))
  | _, _, _, _, _, _, .abort da, θ, hθ => .abort (substDer da θ hθ)

/-- The assignment of a continuation at a reply shape: the older slots through
the shape's weakening, the reply as the shape's value over its fresh slots. -/
def openAssign {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m} {R : Ty α}
    (σ : Assignment Γ Δ) (s : Shape R) : Assignment (Γ.snoc R) (s.extend Δ).2 :=
  Assignment.snoc (fun i => (σ i).rename (s.weaken Δ)) (s.symbol Δ)

/-- Retype the newest slot of an assignment along a type equation. -/
def castAssign {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m} {A A' : Ty α}
    (h : A = A') (σ : Assignment (Γ.snoc A') Δ) : Assignment (Γ.snoc A) Δ :=
  h ▸ σ

/-! ## Views of requests and tests -/

/-- `a` is an effectful primitive applied to value syntax. -/
structure ReqView {n : Nat} (Γ : BoundCtx (Ty α) n) (a : Tm Empty Σ' n) (A : Ty α) where
  k : K
  p : P k
  v : Tm Empty Σ' n
  dv : Derivation Σ' Γ₀ Γ v (src k)
  hv : isValue v = true
  hA : A = trg k
  ha : a = .op (TSig.eprim k p) v

def reqView {n : Nat} {Γ : BoundCtx (Ty α) n} : {a : Tm Empty Σ' n} → {A : Ty α} →
    Derivation Σ' Γ₀ Γ a A → Option (ReqView Γ a A)
  | _, _, .op (f := .prim (.inl k) p) (a := v) dv =>
    if h : isValue v then some ⟨k, p, v, dv, h, rfl, rfl⟩ else none
  | _, _, _ => none

/-- `e` is the test applied to value syntax. -/
structure TestView {n : Nat} (Γ : BoundCtx (Ty α) n) (e : Tm Empty Σ' n) (C : Ty α) where
  v : Tm Empty Σ' n
  dv : Derivation Σ' Γ₀ Γ v (.base a₀)
  hv : isValue v = true
  hC : C = .coprod .unit .unit
  he : e = .op TSig.test v

def testView {n : Nat} {Γ : BoundCtx (Ty α) n} : {e : Tm Empty Σ' n} → {C : Ty α} →
    Derivation Σ' Γ₀ Γ e C → Option (TestView Γ e C)
  | _, _, .op (f := .prim (.inr ()) ()) (a := v) dv =>
    if h : isValue v then some ⟨v, dv, h, rfl, rfl⟩ else none
  | _, _, _ => none

/-! ## Identity assignments -/

/-- The symbolic value of an atom slot. -/
def slotSym {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) :
    (X : Ty α) → Γ.get i = X → (∃ a, X = .base a) → Symbol Γ X
  | .base a, h, _ => .var i a h
  | .unit, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .empty, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .product _ _, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)
  | .coprod _ _, _, hx => False.elim (by obtain ⟨_, h⟩ := hx; cases h)

/-- The variables of an atomic context, as symbolic values. -/
def atomAssign {n : Nat} {Γ : BoundCtx (Ty α) n} (hΓ : Atomic Γ) : Assignment Γ Γ :=
  fun i => slotSym i (Γ.get i) rfl (hΓ i)

/-! ## The normalizer -/

section Norm

variable {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}

/-- The leaf of a term: substituted, with its substituted derivation. -/
def normLeaf {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ Γ t A)
    (σ : Assignment Γ Δ) : BT Δ A :=
  .leaf (substDer d σ.terms (fun i => (σ i).derivation))

/-- `let x = a in b`: bind a value, or make a request on a value. -/
def normLet {a : Tm Empty Σ' n} {A B : Ty α} (σ : Assignment Γ Δ) (da : Derivation Σ' Γ₀ Γ a A)
    (rec : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → Assignment (Γ.snoc A) Δ' → BT Δ' B)
    (leaf : BT Δ B) : BT Δ B :=
  if h : isValue a then rec (Assignment.snoc σ (evalValue σ da h)) else
    match reqView da with
    | some r => .req r.k r.p (Free.ofSymbol (evalValue σ r.dv r.hv))
        (fun s => rec (castAssign r.hA (openAssign σ s)))
    | none => leaf

/-- `let (x, y) = e in c`: unpack a value. -/
def normLet₂ {e : Tm Empty Σ' n} {A B C : Ty α} (σ : Assignment Γ Δ)
    (de : Derivation Σ' Γ₀ Γ e (.product A B))
    (rec : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → Assignment ((Γ.snoc A).snoc B) Δ' → BT Δ' C)
    (leaf : BT Δ C) : BT Δ C :=
  if h : isValue e then
    match evalValue σ de h with
    | .pair x y => rec (Assignment.snoc (Assignment.snoc σ x) y)
  else leaf

/-- `case e of …`: select the branch of a value, or test an atom value. -/
def normCase {e : Tm Empty Σ' n} {A B C : Ty α} (σ : Assignment Γ Δ)
    (de : Derivation Σ' Γ₀ Γ e (.coprod A B))
    (recL : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → Assignment (Γ.snoc A) Δ' → BT Δ' C)
    (recR : {m' : Nat} → {Δ' : BoundCtx (Ty α) m'} → Assignment (Γ.snoc B) Δ' → BT Δ' C)
    (leaf : BT Δ C) : BT Δ C :=
  if h : isValue e then
    match evalValue σ de h with
    | .inl x => recL (Assignment.snoc σ x)
    | .inr y => recR (Assignment.snoc σ y)
  else
    match testView de with
    | some tv =>
      match evalValue σ tv.dv tv.hv with
      | .var j _ hj =>
        .test j hj (recL (Assignment.snoc σ ((Ty.coprod.inj tv.hC).1 ▸ .unit)))
          (recR (Assignment.snoc σ ((Ty.coprod.inj tv.hC).2 ▸ .unit)))
    | none => leaf

end Norm

/-- **The normalizer.** -/
def BTree.norm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Σ' n} → {A : Ty α} →
    Derivation Σ' Γ₀ Γ t A → {m : Nat} → {Δ : BoundCtx (Ty α) m} → Assignment Γ Δ → BT Δ A
  | _, _, _, _, d@(.let₁ da db), _, _, σ => normLet σ da (fun σ' => BTree.norm db σ') (normLeaf d σ)
  | _, _, _, _, d@(.let₂ de dc), _, _, σ =>
    normLet₂ σ de (fun σ' => BTree.norm dc σ') (normLeaf d σ)
  | _, _, _, _, d@(.case de dl dr), _, _, σ =>
    normCase σ de (fun σ' => BTree.norm dl σ') (fun σ' => BTree.norm dr σ') (normLeaf d σ)
  | _, _, _, _, d@(.fv _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@.bv, _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.op _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@.unit, _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.pair _ _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.inl _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.inr _), _, _, σ => normLeaf d σ
  | _, _, _, _, d@(.abort _), _, _, σ => normLeaf d σ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
