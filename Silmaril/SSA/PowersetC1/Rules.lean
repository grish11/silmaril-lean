module

public import Silmaril.SSA.AssertionPowerset.Derived.Thms

/-!
# Finitary rules for historical powerset assertions

Neel Krishnaswami, `lab-assertions-powerset.md` §§1.3, 3–4, 7.4.
This presentation uses the full predicate oracle. A proof is a single
tree even for an infinite sort or a call with infinitely many results.
The parameters `I` are logical variables absent from the erased program.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetC1.Finite

open _root_.SSA SSA.SepAlg AssertionPowerset

universe u
variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)

/-- Input assertion indexed by all immutable data and ghost parameters. -/
abbrev Pred (I : Type u) (Γ : Ctx S) (P : S.CTy) := I → C.Refine Γ P

variable {C} {I : Type u} {Γ : Ctx S} {P : S.CTy} {A B : S.Ty} {M N : S.LTy}

def extend (Q : Pred C I Γ P) : Pred C I (A :: Γ) P := fun i δ => Q i δ.1

def combine (K : Pred C I Γ (.lab M)) (J : Pred C I Γ (.lab N)) :
    Pred C I Γ (.lab (.prod M N)) := fun i γ => Sum.elim (K i γ) (J i γ)

def framed (U : Pred C I Γ P) (F : I → C.Env Γ → Set H) : Pred C I Γ P :=
  fun i γ x => star (U i γ x) (F i γ)

/-- The hypothesis introduced by pure let or one branch of case. -/
def restrict (U : Pred C I Γ .reg) (test : C.Env Γ → C.impl.ty A → Prop) :
    Pred C I (A :: Γ) .reg := fun i δ _ => {h | h ∈ U i δ.1 .unit ∧ test δ.1 δ.2}

noncomputable def splitPair (U : Pred C I Γ .reg) (v : Tm S .pure Γ (.prod A B)) :
    Pred C I (B :: A :: Γ) .reg :=
  fun i δ _ => {h | h ∈ U i δ.1.1 .unit ∧ C.interp.interpP v δ.1.1 = (δ.1.2, δ.2)}

/-- In an op rule, the frame and ghost are fixed before binding the result. -/
structure Witness (C : Spec H S) (I : Type u) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) where
  ghost : ∀ (_ : I) γ, (C.contract f (C.interp.interpP v γ)).Ghost
  frame : I → C.Env Γ → Set H

variable {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}

noncomputable def Witness.pre (a : Witness C I f v) : Pred C I Γ .reg := fun i γ _ =>
  star ((C.contract f _).pre (a.ghost i γ)) (a.frame i γ)

noncomputable def Witness.post (a : Witness C I f v) : Pred C I (S.etrg f :: Γ) .reg :=
  fun i δ _ => star ((C.contract f _).post (a.ghost i δ.1) δ.2) (a.frame i δ.1)

variable (C)

/-- §3 with logical entailment interpreted by inclusion. Subtyping
and narrowing are combined with consequence. The union of inputs is
the meet of label types. -/
inductive Typing : {I : Type u} → {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} →
    LTm S Γ L P → Pred C I Γ P → Pred C I Γ (.lab L) → Prop
  | stoup {I Γ L} (Q : Pred C I Γ (.lab L)) : Typing .stoup Q Q
  | top {I Γ L} (U : Pred C I Γ (.lab .top)) (Q : Pred C I Γ (.lab L)) : Typing .top U Q
  | fst {I Γ L M N U Q} {t : Lbl S Γ L (.prod M N)} :
      Typing (I := I) t U Q → Typing (.fst t) (fun i γ x => U i γ (.inl x)) Q
  | snd {I Γ L M N U Q} {t : Lbl S Γ L (.prod M N)} :
      Typing (I := I) t U Q → Typing (.snd t) (fun i γ x => U i γ (.inr x)) Q
  | pair {I Γ L M N U V Q} {t : Lbl S Γ L M} {s : Lbl S Γ L N} :
      Typing (I := I) t U Q → Typing s V Q → Typing (.pair t s) (combine U V) Q
  | lam {I Γ L A U Q} {r : Reg S (A :: Γ) L} :
      Typing (I := I) r U (extend Q) → Typing (.lam r) (fun i γ x => U i (γ, x) .unit) Q
  | app {I Γ L A U Q} {t : Lbl S Γ L (.arr A)} (v : Tm S .pure Γ A) :
      Typing (I := I) t U Q → Typing (.app t v) (fun i γ _ => U i γ (C.interp.interpP v γ)) Q
  | let_ {I Γ L A U Q} (v : Tm S .pure Γ A) {r : Reg S (A :: Γ) L} :
      Typing (I := I) r (restrict U (fun γ x => C.interp.interpP v γ = x)) (extend Q) →
      Typing (.let_ v r) U Q
  | letpair {I Γ L A B U Q} (v : Tm S .pure Γ (.prod A B)) {r : Reg S (B :: A :: Γ) L} :
      Typing (I := I) r (splitPair U v) (extend (extend Q)) → Typing (.letpair v r) U Q
  | case {I Γ L A B U Q} (v : Tm S .pure Γ (.sum A B))
      {r : Reg S (A :: Γ) L} {s : Reg S (B :: Γ) L} :
      Typing (I := I) r (restrict U (fun γ x => C.interp.interpP v γ = .inl x)) (extend Q) →
      Typing s (restrict U (fun γ x => C.interp.interpP v γ = .inr x)) (extend Q) →
      Typing (.case v r s) U Q
  | abort {I Γ L U Q} (v : Tm S .pure Γ .zero) : Typing (I := I) (L := L) (.abort v) U Q
  | op {I Γ L f Q} {v : Tm S .pure Γ (S.esrc f)} {r : Reg S (S.etrg f :: Γ) L}
      (a : Witness C I f v) : Typing r a.post (extend Q) → Typing (.op f v r) a.pre Q
  | slet {I Γ L M P K U Q} {s : Lbl S Γ L M} {t : LTm S Γ M P} :
      Typing (I := I) s K Q → Typing t U K → Typing (.slet s t) U Q
  | fix {I Γ L M N K J Q} {s : Lbl S Γ L M} {t : Lbl S Γ (.prod M N) N} :
      Typing (I := I) s K Q → Typing t J (combine K J) → Typing (.fix s t) J Q
  | conseq {I Γ L P U V Q R} {t : LTm S Γ L P} :
      Typing (I := I) t U Q → V ≤ U → Q ≤ R → Typing t V R
  | union {I Γ L P U V Q} {t : LTm S Γ L P} :
      Typing (I := I) t U Q → Typing t V Q → Typing t (U ⊔ V) Q
  | existsGhost {I J : Type u} {Γ L P} {t : LTm S Γ L P}
      {U : Pred C (I × J) Γ P} {Q : Pred C I Γ (.lab L)} :
      Typing t U (fun ij => Q ij.1) → Typing t (fun i γ x => ⋃ j, U (i, j) γ x) Q
  | existsData {I Γ L P A} {t : LTm S Γ L P} {U : Pred C I (A :: Γ) P} {Q} :
      Typing t.wk U (extend Q) → Typing t (fun i γ x => ⋃ y, U i (γ, y) x) Q
  | empty {I Γ L P} (t : LTm S Γ L P) (Q : Pred C I Γ (.lab L)) : Typing t ⊥ Q
  | frame {I Γ L P U Q} {t : LTm S Γ L P} (F : I → C.Env Γ → Set H) :
      Typing t U Q → Typing t (framed U F) (framed Q F)

end Silmaril.SSA.PowersetC1.Finite
