module

public import Silmaril.SSA.LexEquations.Normal.Thms

/-!
# One iteration per lexical where

New lowering for Neel Krishnaswami's *ssa-v2*, `notes/ssa.md` §2.4,
using the pinned lexical and λ_iter syntax. See `NOTICES/KrishnaswamiSSA`.
The entry runs before the loop. Only the blocks run inside it.
-/

@[expose] public section

namespace SSA.LexicalComparison

open LexEquations

variable {S : Sig} {Γ : Ctx S} {B : S.Ty}

/-- The local label record occurs once. Its projections share a stoup binder. -/
def sharedCat {L : Ctx S} (N : Ctx S) (f : Lbl S Γ (lty L) (lty N)) :
    Lbl S Γ (lty L) (lty (N ++ L)) :=
  .slet (.pair .stoup f) (LTm.cat N (.fst .stoup) (.snd .stoup))

/-- Reassociate a tag for `N ++ L` into an exit (left) or a local label (right). -/
def splitTag (N L : Ctx S) :
    Tm S .imp ((lty (N ++ L)).erase :: Γ) (.sum (lty L).erase (lty N).erase) :=
  (LTm.cat N (.fst .stoup) (.snd .stoup) :
    Lbl S Γ (.prod (lty L) (lty N)) (lty (N ++ L))).D

/-- Case analysis on the sum of the block parameter types, including its empty base. -/
def selectBlock : (N : Ctx S) → (∀ ⦃A : S.Ty⦄, Var N A → Tm S .imp (A :: Γ) B) →
    Tm S .imp ((lty N).erase :: Γ) B
  | [], _ => .abort (.var .z)
  | _ :: N, w => .case (.var .z) (selectBlock N fun _ x => w (.s x)).wk₁ (w .z).wk₁

/-- Process the tag returned by a where entry. An external exit bypasses
the loop. Each block returns either an exit or the next loop state. -/
def runGroup (N L : Ctx S)
    (w : ∀ ⦃A : S.Ty⦄, Var N A → Tm S .imp (A :: Γ) (lty (N ++ L)).erase) :
    Tm S .imp ((lty (N ++ L)).erase :: Γ) (lty L).erase :=
  let step := selectBlock N fun _ x => Tm.let_ (w x) (splitTag N L)
  let loop := Tm.iter (.var .z) step.wk₁
  .let_ (splitTag N L) (Tm.case (.var .z) (.var .z) loop.wk₁).wk₁

/-- A structured λ_iter representative. Every expression is evaluated at
its original site. The output type is the erased record of exits. -/
def lower : {Γ L : Ctx S} → Rgn S Γ L → Tm S .imp Γ (lty L).erase
  | _, _, .br x a => (exitTag x a).up
  | _, _, .let_ a r => .let_ (widen a) (lower r)
  | _, _, .letpair a r => .letpair (widen a) (lower r)
  | _, _, .case a r s => .case (widen a) (lower r) (lower s)
  | _, L, .wh N r W => .let_ (lower r) (runGroup N L fun _ x => lower (W x))

/-- List the depth of every iteration node, in syntax order. The seed
runs at the surrounding depth. Only the step is under the new loop. -/
def iterDepths : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Nat → List Nat
  | _, _, _, .var _, _ | _, _, _, .unit, _ => []
  | _, _, _, .pop _ a, d | _, _, _, .eop _ a, d | _, _, _, .abort a, d
  | _, _, _, .inl a, d | _, _, _, .inr a, d => iterDepths a d
  | _, _, _, .let_ a b, d | _, _, _, .letpair a b, d
  | _, _, _, .pair a b, d => iterDepths a d ++ iterDepths b d
  | _, _, _, .case a l r, d => iterDepths a d ++ iterDepths l d ++ iterDepths r d
  | _, _, _, .iter a b, d => iterDepths a d ++ d :: iterDepths b (d + 1)

/-- Visit the block family in declaration order (oldest first). -/
def blockDepths : (N : Ctx S) → (∀ ⦃A : S.Ty⦄, Var N A → List Nat) → List Nat
  | [], _ => []
  | _ :: N, f => blockDepths N (fun _ x => f (.s x)) ++ f .z

/-- List where groups in entry-then-block order. Count each group once,
including empty ones. Ignore any loops internal to the expressions. -/
def whereDepths : {Γ L : Ctx S} → Rgn S Γ L → Nat → List Nat
  | _, _, .br _ _, _ => []
  | _, _, .let_ _ r, d | _, _, .letpair _ r, d => whereDepths r d
  | _, _, .case _ r s, d => whereDepths r d ++ whereDepths s d
  | _, _, .wh N r W, d =>
      whereDepths r d ++ d :: blockDepths N (fun _ x => whereDepths (W x) (d + 1))

end SSA.LexicalComparison
