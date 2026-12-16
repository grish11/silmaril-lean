module

public import Silmaril.SSA.Krishnaswami.Trans.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Defs.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/-!
# Syntax tests for Neel Krishnaswami's sequential calculi

New comparisons for *ssa-v2*, `notes/lambda-iter-and-eec.md` §§1–3, 6 and
`notes/proofs.md` §§0, 6, 7 at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.CalculiTranslations

variable {S : Sig}

/-- A structural test independent of the effect index. Inspect both branches of a case. -/
def effectFree {ε : Eff} {Γ : Ctx S} {A : S.Ty} : Tm S ε Γ A → Bool
  | .var _ | .unit => true
  | .eop .. | .iter .. => false
  | .pop _ a | .inl a | .inr a | .abort a => effectFree a
  | .let_ a b | .pair a b | .letpair a b => effectFree a && effectFree b
  | .case a b c => effectFree a && (effectFree b && effectFree c)

/-- The first-order data grammar. `U` is itself a linear function type. -/
def isData {B : Type} : EEC.VTy B → Bool
  | .base _ | .unit | .zero => true
  | .prod a b | .sum a b => isData a && isData b
  | .lolli .. => false

/-- The variable at the head of the value context is bound and then ignored. -/
def ignoreMap (S : Sig) (P : EEC.CTy S.Base) :
    EEC.Cmp S [.lolli P P, .lolli P P] (some P) P :=
  .let_ (.var .z) .stoup

/-- η-expansion of the remaining free linear map contains a linear application. -/
def expandMap (S : Sig) (P : EEC.CTy S.Base) : EEC.Val S [.lolli P P] (.lolli P P) :=
  .llam (.lapp (.var .z) .stoup)

/-- Region contexts with at most one occurrence of the supplied region. The
case join and loop body have their own bound stoup. Neither can access the
hole. Renaming and substitution affect only data variables. -/
inductive Affine (L : S.LTy) : {Γ Δ : Ctx S} → (Reg S Γ L → Reg S Δ L) → Prop
  | ren {Γ Δ} (ρ : Ren Γ Δ) : Affine L (fun r => r.ren ρ)
  | subst {Γ Δ} (σ : Subst Γ Δ) : Affine L (fun r => r.subst σ)
  | abort {Γ Δ} (v : Tm S .pure Δ .zero) : Affine L (fun _ : Reg S Γ L => .abort v)
  | bind {Γ A} (v : Tm S .pure Γ A) : Affine L (fun r => .let_ v r)
  | split {Γ A B} (v : Tm S .pure Γ (.prod A B)) : Affine L (fun r => .letpair v r)
  | op {Γ} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) : Affine L (fun r => .op f v r)
  | join {Γ A} (u : Reg S Γ (.arr A)) : Affine L (fun r => .slet (.lam r) u)
  | loop {Γ A B} (u : Lbl S Γ (.prod (.arr B) (.arr A)) (.arr A)) (v : Tm S .pure Γ A) :
      Affine L (fun r => .app (.fix (.lam r) u) v)
  | comp {Γ Δ Θ} {f : Reg S Δ L → Reg S Θ L} {g : Reg S Γ L → Reg S Δ L} :
      Affine L f → Affine L g → Affine L (fun r => f (g r))

/-- Number of syntactic references to the incoming stoup. A stoup let and
a fix rebind it in their second operand. This is not a dynamic jump count. -/
def uses {Γ : Ctx S} {L : S.LTy} {P : S.CTy} : LTm S Γ L P → Nat
  | .stoup => 1
  | .top | .abort _ => 0
  | .fst t | .snd t | .lam t | .app t _ | .slet t _ | .fix t _ => uses t
  | .let_ _ r | .op _ _ r | .letpair _ r => uses r
  | .pair t u | .case _ t u => uses t + uses u

/-- The two projections of the label record are selected by a data tag. -/
def combine (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    EEC.Cmp S [] (some (.with_ (.arr A P) (.arr B P))) (.arr (.sum A B) P) :=
  .lam (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))

/-- Supply the two tags separately to the same label. -/
def separate (A B : EEC.VTy S.Base) (P : EEC.CTy S.Base) :
    EEC.Cmp S [] (some (.arr (.sum A B) P)) (.with_ (.arr A P) (.arr B P)) :=
  .pair (.lam (.app .stoup (.inl (.var .z)))) (.lam (.app .stoup (.inr (.var .z))))

namespace Factorial

/-- The arithmetic symbols of the example in §3.2. No arithmetic laws are assumed. -/
inductive Instruction | isZero | pred | mul | one

abbrev number := Ty.base ()
abbrev state := Ty.prod number number

abbrev signature : Sig where
  Base := Unit
  POp := Instruction
  EOp := Empty
  psrc
    | .isZero | .pred => number
    | .mul => state
    | .one => .unit
  ptrg
    | .isZero => .sum .unit .unit
    | _ => number
  esrc := Empty.elim
  etrg := Empty.elim

def start : Tm signature .pure [number] state :=
  .pair (.var .z) (Tm.pop (S := signature) Instruction.one .unit)

-- Inside the two branches, the head is the unit payload of the test.
def accumulator : Tm signature .pure [.unit, number, number, state, number] number :=
  .var (.s .z)

def next : Tm signature .pure [.unit, number, number, state, number] state :=
  .pair (Tm.pop (S := signature) Instruction.pred (.var (.s (.s .z))))
    (Tm.pop (S := signature) Instruction.mul (.pair accumulator (.var (.s (.s .z)))))

def tagged : Tm signature .pure [state, number] (.sum number state) :=
  .letpair (.var .z) (.case (Tm.pop (S := signature) Instruction.isZero (.var (.s .z)))
    (.inl accumulator) (.inr next))

def jumps : Reg signature [state, number] (.prod (.arr number) (.arr state)) :=
  .letpair (.var .z) (.case (Tm.pop (S := signature) Instruction.isZero (.var (.s .z)))
    (.app (.fst .stoup) accumulator) (.app (.snd .stoup) next))

def direct : Tm signature .imp [number] number := .iter start.up tagged.up

def labels : Reg signature [number] (.arr number) := .app (.fix .stoup (.lam jumps)) start

end Factorial

/-- A sequence of binary tests. With sharing each pair of arms jumps to
one copy of the remaining region. Without it each arm contains that copy. -/
def tests (S : Sig) (share : Bool) : Nat → Reg S [.sum .unit .unit] (.arr .unit)
  | 0 => .app .stoup .unit
  | n + 1 =>
    let r := tests S share n
    if share then
      .slet (.lam (A := .unit) r.wk)
        (.case (.var .z) (.app .stoup .unit) (.app .stoup .unit))
    else .case (.var .z) r.wk r.wk

/-- Type of a complete binary tree of units. -/
def pairType (S : Sig) : Nat → S.Ty
  | 0 => .unit
  | n + 1 => .prod (pairType S n) (pairType S n)

/-- Bind the previous expression or inline it twice. -/
def pairs (S : Sig) (share : Bool) : (n : Nat) → Tm S .pure [] (pairType S n)
  | 0 => .unit
  | n + 1 =>
    let a := pairs S share n
    if share then .let_ a (.pair (.var .z) (.var .z)) else .pair a a

end SSA.CalculiTranslations
