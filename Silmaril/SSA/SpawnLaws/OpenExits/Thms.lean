module

public import Silmaril.SSA.SpawnLaws.OpenExits.Defs
import Silmaril.Proofs.SSA.SpawnLaws.OpenExits.Criterion
import Silmaril.Proofs.SSA.SpawnLaws.OpenExits.Terms

/-! # When open SSA outcomes agree with a lifted sequential image -/

public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

attribute [local instance] Machine.instNominalPUnit

variable {c : Tree S.R (X × Th 𝔸 S)} {d : Tree S.R X} {P : Set W} {Q : Set ((X × Th 𝔸 S) × W)}

/-- Any framed exit of a lift returns the finished thread, even after renaming. -/
theorem lift_finished (hE : M.Equivariant) (hd : Tree.FinSupp 𝔸 d) :
    FinishedExits M (Sched.lift 𝔸 d) P :=
  Proofs.lift_finished hE hd

/-- For a safe tree agreement reflects the absence of live children at exits. -/
theorem finished_of_agree {c' : Tree S.R (X × Th 𝔸 S)} (hc : M.Triple c P Q)
    (a : M.Agree c c' P) (h : FinishedExits M c' P) : FinishedExits M c P :=
  Proofs.finished_of_agree hc a h

variable (hE : M.Equivariant) (hI : M.NoInvent) (sc : Tree.FinSupp 𝔸 c) (sd : Tree.FinSupp 𝔸 d)

include hE hI sc in
/-- If every exiting child has finished, closing and lifting preserves the open observation. -/
theorem finished_agree (hc : M.Triple c P Q) (h : FinishedExits M c P) :
    M.Agree c (Sched.lift 𝔸 (Sched.close c)) P :=
  Proofs.finished_agree hE hI sc hc h

include hE hI sc sd in
/-- Exact open criterion in the original machine for any finitely supported image. -/
theorem open_iff (hc : M.Triple c P Q) :
    M.Agree c (Sched.lift 𝔸 d) P ↔ M.Agree (Sched.close c) d P ∧ FinishedExits M c P :=
  Proofs.open_iff hE hI sc sd hc

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

attribute [local instance] Machine.instNominalPUnit

variable {s : STm I Γ l} {P : Assn I Γ}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (progress : Progress I)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
    Sg.ax L r r' P → EqReg L r r' P)

include hE hI hW hW2 progress hSg hAx in
/-- For derived local terms, the sole remaining open-image condition is the child at exit. -/
theorem serial_open_iff (d : DerS Sg 𝓔 L s P) (n : LocalThreads s) (γ : I.env Γ) :
    I.M.Agree (s.den γ) (Sched.lift 𝔸 ((serialS s).den γ)) (P.sat γ) ↔
      FinishedExits I.M (s.den γ) (P.sat γ) :=
  Proofs.serial_open_iff hE hI hW hW2 progress hSg hAx d n γ

include hE in
/-- The negative spawn effect is a sufficient syntactic test. -/
theorem finished_of_effect (z : maySpawn s = false) (γ : I.env Γ) :
    FinishedExits I.M (s.den γ) (P.sat γ) :=
  Proofs.finished_of_effect hE z γ

/-- The escaping loop has a derivation in the original spawn calculus. -/
theorem escape_typed : DerS Sg 𝓔 (.arr .unit .emp Fx.one) (escapeLoop I Γ) .emp :=
  Proofs.escape_typed

/-- All leaves satisfy the locality and no-inhale conditions. -/
theorem escape_local : LocalThreads (escapeLoop I Γ) :=
  Proofs.escape_local

variable (γ : I.env Γ)

/-- The open term is an immediate return with a divergent child. -/
theorem escape_open : (escapeLoop I Γ).den γ =
    Tree.ret (PUnit.unit, Tree.fs 𝔸 (⊥ : I.T PUnit)) :=
  Proofs.escape_open γ

/-- Closing the term diverges. -/
theorem escape_closed : Sched.close ((escapeLoop I Γ).den γ) = ⊥ :=
  Proofs.escape_closed γ

/-- The main thread returns before the child finishes, even with empty ownership. -/
theorem escape_not_finished : ¬ FinishedExits I.M ((escapeLoop I Γ).den γ) {emp} :=
  Proofs.escape_not_finished γ

/-- The sequential image diverges too. -/
theorem escape_image : (serialS (escapeLoop I Γ)).den γ = ⊥ :=
  Proofs.escape_image γ

/-- The open term and the lifted image differ on every initial state. -/
theorem escape_out_ne (w : W) :
    I.M.out ((escapeLoop I Γ).den γ) w ≠
      I.M.out (Sched.lift 𝔸 ((serialS (escapeLoop I Γ)).den γ)) w :=
  Proofs.escape_out_ne γ w

/-- A positive spawn effect does not preclude agreement, even as an equation of trees. -/
theorem finished_spawn :
    ∃ s : STm I Γ (.arr .unit), maySpawn s = true ∧
      s.den γ = Sched.lift 𝔸 ((serialS s).den γ) :=
  Proofs.finished_spawn γ

end Silmaril.SSA.SpawnLaws
