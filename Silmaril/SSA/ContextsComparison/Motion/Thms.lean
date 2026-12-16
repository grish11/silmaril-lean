module

public import Silmaril.SSA.ContextsComparison.Motion.Defs
public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Exhale
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Havoc
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Inhale
import Silmaril.Proofs.SSA.ContextsComparison.Motion.Regions

/-! # Exchange and absorption of havoc along moving frames -/

public section

namespace SSA.ContextsComparison.Motion

section Prefixes

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
variable {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)] {M : Machine 𝔸 S W}

local notation "G" => ghostSig 𝔸 S El W
local notation "gm" => Machine.withGhostT El M

variable {a : (ghostSig 𝔸 S El W).Act} {i : I} {Q : Fam 𝔸 (El i) W}
  {D : Finset 𝔸} {h p u : W}

/-- Inhale can cross a local action that never enables an incompatible
frame. The two orders return the action result. No availability or
determinacy assumption is made on the inhaled family. -/
theorem exchange_inhale (hW : NomSepAlg.W1 𝔸 W) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nf : NoFree gm a) (ok : (gm).step a h ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (two (inhA S i Q) a fun _ y => y) (two a (inhA S i Q) fun y _ => y) h :=
  Proofs.exchange_inhale hW hI la nf ok hQ ha hh

/-- A determinate exhale exchanges with an independent local action,
which may free. When defined the action must always have a response. -/
theorem exchange_exhale (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (two (exhA S i Q) a fun _ y => y) (two a (exhA S i Q) fun y _ => y) h :=
  Proofs.exchange_exhale hW hE hI la nb hd hp j ok hQ ha hh

/-- Concurrent §4.8, commute-havoc. The family determines the split,
and the local action is defined on the remainder. Responses are nonempty
when defined. The action never creates room for an incompatible frame. -/
theorem commute (hW : NomSepAlg.W1 𝔸 W) (hE : (gm).Equivariant) (hI : (gm).NoInvent)
    (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty) (nf : NoFree gm a)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (before Q (Tree.op a)) (after Q (Tree.op a)) h :=
  Proofs.commute hW hE hI la nb nf hd hp j ok hQ ha hh

/-- Concurrent §4.8, havoc-past. The second havoc absorbs the first
even if the intervening action frees. W2 permits renaming a temporary
replacement of the original part. -/
theorem past (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hE : (gm).Equivariant)
    (hI : M.NoInvent) (la : (gm).LocalAct a) (nb : ∀ w O, (gm).step a w = some O → O.Nonempty)
    (hd : Q.Determinate) {x : El i} (hp : p ∈ Q.sat x) (j : Join u p h) (ok : (gm).step a u ≠ none)
    (hQ : supp Q ⊆ D) (ha : supp a ⊆ D) (hh : supp h ⊆ D) :
    (gm).AgreeNom D (before Q (after Q (Tree.op a))) (after Q (Tree.op a)) h :=
  Proofs.past hW hW2 hE hI la nb hd hp j ok hQ ha hh

end Prefixes

section Regions

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}
  {Q : Assn I Γ} {P : CAssn T Γ} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}

/-- §4.8 at the declared precondition of a primitive, with an arbitrary
threaded suffix. Use AgreeAt.teqAt or AgreeAt.poolEqAt with both validities. -/
theorem commute_region (hW : NomSepAlg.W1 𝔸 W) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (la : ∀ x, I.mach.LocalAct ⟨f, x⟩) (nb : ∀ x w O, I.mach.step ⟨f, x⟩ w = some O → O.Nonempty)
    (nf : ∀ x, NoFree I.mach ⟨f, x⟩) (sp : Spec I f) {fr : Prop} (valid : sp.Valid fr)
    (e : Tm S .pure Γ sp.G) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star (sp.preAt v e))).star .top))
    (r : CTm T (S.etrg f :: Γ) l .reg) :
    AgreeAt (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r)) P :=
  Proofs.commute_region hW hE hI la nb nf sp valid e hd pre r

/-- §4.8 for action sequences with a final havoc. No no-free premise. -/
theorem past_region (hW : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (la : ∀ x, I.mach.LocalAct ⟨f, x⟩) (nb : ∀ x w O, I.mach.step ⟨f, x⟩ w = some O → O.Nonempty)
    (sp : Spec I f) {fr : Prop} (valid : sp.Valid fr) (e : Tm S .pure Γ sp.G)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (pre : P.Entails ((liftA T (Q.star (sp.preAt v e))).star .top))
    (r : CTm T (S.etrg f :: Γ) l .reg) :
    AgreeAt (CTm.havoc Q (.op f v (CTm.havoc Q.wk r))) (.op f v (CTm.havoc Q.wk r)) P :=
  Proofs.past_region hW hW2 hE hI la nb sp valid e hd pre r

end Regions

end SSA.ContextsComparison.Motion
