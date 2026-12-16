module

public import Silmaril.SSA.IndexedKrishnaswami.Unpack
public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-!
# Ordered ANF and strict SSA trees

The binding and scope rules are adapted from Neel Krishnaswami’s *ssa-v2*,
`lean/SSA/Ord/Strict.lean`. See `NOTICES/KrishnaswamiSSA`. The indexed
grammars and translations are new. Both grammars restrict inputs to
ordinary SSA values. Only ANF allows an instruction inside a case arm.
-/

@[expose] public section

namespace SSA.Indexed

open SSA.Ord (ARgn SRgn Val)

variable {S : Sig} {d : Dialect} {Γ L : Ctx S}

namespace NormalTree

/-- Interpret an ordered product pattern using only a value let and a
pair let. The telescope includes the residual products. -/
def unpack {B : Ctx S → Ctx S → Type}
    (one : ∀ {Δ A}, Val S Δ A → B (A :: Δ) L → B Δ L)
    (pair : ∀ {Δ A C}, Val S Δ (.prod A C) → B (C :: A :: Δ) L → B Δ L) :
    {Γ : Ctx S} → {n : Nat} → (X : Fin n → S.Ty) → Val S Γ (product.fold X) →
      B (SSA.Ord.ext Γ (bindings X)) L → B Γ L
  | _, 0, _, v, t => one v t
  | _, 1, _, v, t => one v t
  | _, 2, _, v, t => pair v t
  | _, _ + 3, X, v, t => pair v (unpack one pair (fun i => X i.succ) (.var .z) t)

/-- The ANF spelling of Krishnaswami's derived region abort. The local
label has an empty payload. This also works when there are no outer exits. -/
def impossible : ARgn S (.zero :: Γ) L :=
  .wh [.zero] (.br .z (.var .z)) fun _ x => .br x.appL (.var .z)

def arms {A B : S.Ty} (l : ARgn S (A :: Γ) L) (r : ARgn S (B :: Γ) L) :
    ARgn S (.sum A B :: Γ) L :=
  .case (.var .z) (l.ren Ren.wk.lift) (r.ren Ren.wk.lift)

/-- In ANF a singleton can bind its payload directly. -/
def cases {n : Nat} (X : Fin n → S.Ty) (v : Val S Γ (sum.fold X))
    (k : ∀ i, ARgn S (X i :: Γ) L) : ARgn S Γ L :=
  sum.switch (Q := fun a => ARgn S (a :: Γ) L)
    (fun x => .let_ x impossible) ARgn.let_ ARgn.case impossible arms X v k

end NormalTree

/-- Ordered ANF. An instruction binds its result before control proceeds. -/
inductive AnfTree (d : Dialect) (S : Sig) : Ctx S → Ctx S → Type
  | br {Γ L : Ctx S} {A : S.Ty} : Var L A → Atom d S Γ A → AnfTree d S Γ L
  | let_ {Γ L : Ctx S} {A : S.Ty} : Atom d S Γ A → AnfTree d S (A :: Γ) L → AnfTree d S Γ L
  | pop {Γ L : Ctx S} (p : S.POp) :
      Atom d S Γ (S.psrc p) → AnfTree d S (S.ptrg p :: Γ) L → AnfTree d S Γ L
  | eop {Γ L : Ctx S} (e : S.EOp) :
      Atom d S Γ (S.esrc e) → AnfTree d S (S.etrg e :: Γ) L → AnfTree d S Γ L
  | abort {Γ L : Ctx S} {A : S.Ty} : Atom d S Γ .zero → AnfTree d S (A :: Γ) L → AnfTree d S Γ L
  | unpack {Γ L : Ctx S} {n : Nat} (f : Form d n) (X : Fin n → S.Ty) :
      Atom d S Γ (product.fold X) → AnfTree d S (SSA.Ord.ext Γ (bindings X)) L → AnfTree d S Γ L
  | cases {Γ L : Ctx S} {n : Nat} (f : Form d n) (X : Fin n → S.Ty) :
      Atom d S Γ (sum.fold X) → (∀ i, AnfTree d S (X i :: Γ) L) → AnfTree d S Γ L
  | wh {Γ L : Ctx S} (N : Ctx S) :
      AnfTree d S Γ (N ++ L) →
      (∀ ⦃A : S.Ty⦄, Var N A → AnfTree d S (A :: Γ) (N ++ L)) → AnfTree d S Γ L

/-- Strict regions end in a terminator and mutually scoped local blocks.
An indexed terminator arm must itself be an `Exit`. -/
inductive StrictTree (d : Dialect) (S : Sig) : Ctx S → Ctx S → Type
  | tmr {Γ L : Ctx S} (N : Ctx S) :
      Exit d S Γ (N ++ L) →
      (∀ ⦃A : S.Ty⦄, Var N A → StrictTree d S (A :: Γ) (N ++ L)) → StrictTree d S Γ L
  | let_ {Γ L : Ctx S} {A : S.Ty} : Atom d S Γ A → StrictTree d S (A :: Γ) L → StrictTree d S Γ L
  | pop {Γ L : Ctx S} (p : S.POp) :
      Atom d S Γ (S.psrc p) → StrictTree d S (S.ptrg p :: Γ) L → StrictTree d S Γ L
  | eop {Γ L : Ctx S} (e : S.EOp) :
      Atom d S Γ (S.esrc e) → StrictTree d S (S.etrg e :: Γ) L → StrictTree d S Γ L
  | unpack {Γ L : Ctx S} {n : Nat} (f : Form d n) (X : Fin n → S.Ty) :
      Atom d S Γ (product.fold X) → StrictTree d S (SSA.Ord.ext Γ (bindings X)) L → StrictTree d S Γ L

def AnfTree.expand {Γ L : Ctx S} : AnfTree d S Γ L → ARgn S Γ L
  | .br x v => .br x v.expand
  | .let_ v t => .let_ v.expand t.expand
  | .pop p v t => .pop p v.expand t.expand
  | .eop e v t => .eop e v.expand t.expand
  | .abort v t => .abort v.expand t.expand
  | .unpack _ X v t => NormalTree.unpack ARgn.let_ ARgn.letpair X v.expand t.expand
  | .cases _ X v k => NormalTree.cases X v.expand (fun i => (k i).expand)
  | .wh N t W => .wh N t.expand fun _ x => (W x).expand

def StrictTree.expand {Γ L : Ctx S} : StrictTree d S Γ L → SRgn S Γ L
  | .tmr N τ W => .tmr N τ.expand fun _ x => (W x).expand
  | .let_ v t => .let_ v.expand t.expand
  | .pop p v t => .pop p v.expand t.expand
  | .eop e v t => .eop e v.expand t.expand
  | .unpack _ X v t => NormalTree.unpack SRgn.let_ SRgn.letpair X v.expand t.expand

def AnfTree.quote (d : Dialect) {Γ L : Ctx S} : ARgn S Γ L → AnfTree d S Γ L
  | .br x v => .br x (Atom.quote d v)
  | .let_ v t => .let_ (Atom.quote d v) (quote d t)
  | .pop p v t => .pop p (Atom.quote d v) (quote d t)
  | .eop e v t => .eop e (Atom.quote d v) (quote d t)
  | .abort v t => .abort (Atom.quote d v) (quote d t)
  | .letpair v t => .unpack d.pair (two _ _) (Atom.quote d v) (quote d t)
  | .case v l r => .cases d.pair (two _ _) (Atom.quote d v) (Fin.cases (quote d l) (fun _ => quote d r))
  | .wh N t W => .wh N (quote d t) fun _ x => quote d (W x)

def StrictTree.quote (d : Dialect) {Γ L : Ctx S} : SRgn S Γ L → StrictTree d S Γ L
  | .tmr N τ W => .tmr N (Exit.quote d τ) fun _ x => quote d (W x)
  | .let_ v t => .let_ (Atom.quote d v) (quote d t)
  | .pop p v t => .pop p (Atom.quote d v) (quote d t)
  | .eop e v t => .eop e (Atom.quote d v) (quote d t)
  | .letpair v t => .unpack d.pair (two _ _) (Atom.quote d v) (quote d t)

end SSA.Indexed
