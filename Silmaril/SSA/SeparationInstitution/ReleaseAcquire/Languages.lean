module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Thms
import Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Inputs

/-!
# Release/acquire execution at arbitrary λ_lab and SSA inputs

The arguments to a region or label determine the required known names.
Inputs may have any context and exits any label type. The total rule
requires that the exit predicate discharge the root's obligations.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ K : Ctx Std.sig} {l k : Std.sig.LTy}
  {μ : Mode} {L : LTyR (Std.thr A).parts Γ l} {P : CAssn (Std.thr A) Γ}
  {B : LTyR (Std.thr A).parts Γ k} {N : Type}

theorem region {r : CTm (Std.thr A) Γ l .reg} (hr : Concurrent.Region μ L r P)
    (γ : (Std.model A).env Γ) (hd : μ = .tot → Discharged L γ) :
    Runs μ (supp γ) (r.den γ) (entry (P.sat γ)) (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.input_contract (L := L) (μ := μ)
    (fun g => supp g) (fun (t : CTm (Std.thr A) Γ l .reg) g => t.den g) id P.sat r hr γ hd

theorem label {t : CTm (Std.thr A) Γ l (.lab k)} (ht : Concurrent.Label μ L t B)
    (γ : (Std.model A).env Γ) (e : (Std.model A).lab k) (hd : μ = .tot → Discharged L γ) :
    Runs μ (supp γ ∪ supp e) (t.den γ e) (entry (B.at γ e)) (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.input_contract (L := L) (μ := μ)
    (fun g : (Std.model A).env Γ × (Std.model A).lab k => supp g.1 ∪ supp g.2)
    (fun (u : CTm (Std.thr A) Γ l (.lab k)) g => u.den g.1 g.2) Prod.fst
    (fun g => B.at g.1 g.2) t ht (γ, e) hd

/-- Applies to the λ_lab, lexical, strict and ordinary SSA links. The
source program remains the name on both sides of the transfer. -/
theorem compiled_region (f : N → CTm (Std.thr A) Γ l .reg) (r : N)
    (hr : (Native.room (Concurrent.regions (.safety μ)) (Native.codeLink f)).Entails ∅
      (Native.contract P.sat r L.at)) (γ : (Std.model A).env Γ) (hd : μ = .tot → Discharged L γ) :
    Compiled (fun t => (f t).den γ) μ (supp γ) r (entry (P.sat γ))
      (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  (compiled_iff _ _).mpr (region ((Native.implemented_iff ..).mp hr) γ hd)

theorem compiled_label (f : N → CTm (Std.thr A) Γ l (.lab k)) (t : N)
    (ht : (Native.room (Concurrent.labels (.safety μ)) (Native.codeLink f)).Entails ∅
      (Native.contract (fun g => B.at g.1 g.2) t (fun g => L.at g.1)))
    (γ : (Std.model A).env Γ) (e : (Std.model A).lab k) (hd : μ = .tot → Discharged L γ) :
    Compiled (fun u => (f u).den γ e) μ (supp γ ∪ supp e) t (entry (B.at γ e))
      (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  (compiled_iff _ _).mpr (label ((Native.implemented_iff ..).mp ht) γ e hd)

/-- Direct ordinary-SSA nesting on the execution side agrees with the
route through strict syntax on the specification side. -/
theorem ordinary {I : Ord.Iface Std.sig Γ K} {keep : Ord.Lab I.N → Prop}
    {par : I.KLab keep → Option (I.KLab keep)}
    (d : I.Der keep par Γ I.inpName K I.exitName none) (g : Ord.Prog I)
    {M : LTyR (Std.thr A).parts Γ (lty K)}
    (hg : (Native.room (Concurrent.regions (.safety μ)) (Concurrent.ordinary (Std.thr A) d)).Entails ∅
      (Native.contract P.sat g M.at)) (γ : (Std.model A).env Γ) (hd : μ = .tot → Discharged M γ) :
    Compiled (fun t => ((d.reg t).tr.emb (Std.thr A)).den γ) μ (supp γ) g (entry (P.sat γ))
      (Machine.plus (postD M γ (Obs.obs ⊤ ∅))) :=
  (compiled_iff _ _).mpr (region ((Concurrent.ordinary_iff d g μ M P).mp hg) γ hd)

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire
