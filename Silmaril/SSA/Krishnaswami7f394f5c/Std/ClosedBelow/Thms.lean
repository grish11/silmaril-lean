module

public import Silmaril.SSA.Krishnaswami7f394f5c.Std.UnifStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.ClosedBelow.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Std/ClosedBelow
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V7f394f5c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CDerOn.run_tripleTotal_below_std {R : Bool → CRule → Prop}
    {b : Bool} {A : sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {L : LTyR (thr 𝔸).parts [] (.arr A)} {r r' : CTm (thr 𝔸) [] .nil (.arr A) .reg}
    {ε : (eff 𝔸).E []}
    (heq : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P))
    (ht : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r' P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (model 𝔸).Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.V029ee33c.SC.Std.CDerOn.run_tripleTotal_below_std (fun _ _ => SSA.V7f394f5c.SC.Std.unif_std) heq ht hPre

end SSA.V7f394f5c.SC.Std
