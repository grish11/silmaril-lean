module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Contracts

/-!
Open-input extension of Neel Krishnaswami's scheduler argument in
`Conc/Closed.lean`. Use the support of the environment for the exit
predicate and initialize the known names with all the inputs.
-/

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.ReleaseAcquire
open scoped ProdAlg Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx Std.sig} {l : Std.sig.LTy}
  {L : LTyR (Std.thr A).parts Γ l} {γ : (Std.model A).env Γ} {names : Finset A}
  {c : (Std.thr A).Tr ((Std.model A).lab l)} {p : Set (Concurrent.Owned (Std.thr A))}

private theorem part_support (h : Heap A) :
    supp (𝔸 := A) ((h, emp) : Part A (Heap A) (Std.Fml A)) = supp h := by
  rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]

private theorem certified
    (hs : ∀ h ∈ entry p, ∀ D, names ⊆ D → supp h ⊆ D → SafeAt L γ D c ((h, emp), Obs.obs ⊤ ∅)) :
    CertifiedOn names c (entry p) := by
  rintro s h hp ⟨hn, hw, hj, hv⟩
  have hh : supp (𝔸 := A) h ⊆ supp s.memory.heap := by
    rw [Heap.w1 _ _ _ hj]
    exact Finset.subset_union_left
  exact safeD_certified hw hj hv (hs h hp _ hn (hh.trans (Finset.subset_insert _ _)))

private theorem partial_contract
    (hs : ∀ h ∈ entry p, ∀ D, names ⊆ D → supp h ⊆ D → SafeAt L γ D c ((h, emp), Obs.obs ⊤ ∅)) :
    Runs .part names c (entry p) (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) := by
  apply Standard.transfer (hc := certified hs)
  apply (Native.runs_iff ..).mpr
  refine Machine.run_triple_safeT (tot := False) (sem := (Std.thr A).sem) (lvl := (Std.thr A).lvl)
    Std.mt_equivariant Heap.w1 (supports_postD L γ _) ?_
  intro h hp
  refine ⟨names ∪ supp h, Finset.subset_union_right, ?_⟩
  have hsafe := hs h hp _ Finset.subset_union_left Finset.subset_union_right
  exact (Machine.SafeD.safeT id (Std.thr A).lvl hsafe ⊤ ∅).conseq
    (fun _ _ _ hy => ⟨hy, False.elim⟩) (fun _ _ => subset_rfl)

private theorem total_contract (hd : Discharged L γ)
    (hs : ∀ h ∈ entry p, ∀ D, names ⊆ D → supp h ⊆ D → SafeAtT L γ D c ((h, emp), Obs.obs ⊤ ∅) ⊤ ∅) :
    Runs .tot names c (entry p) (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) := by
  apply Standard.transfer (hc := certified fun h hp D hn hh => (hs h hp D hn hh).safeAt)
  apply (Native.runs_iff ..).mpr
  refine Machine.run_tripleTotal (tot := True) (sem := (Std.thr A).sem) (lvl := (Std.thr A).lvl)
    trivial Std.mt_equivariant Heap.w1 (supports_postD L γ _) ?_
  intro h hp
  refine ⟨names ∪ supp h, Finset.subset_union_right, ?_⟩
  have hsafe := hs h hp _ Finset.subset_union_left Finset.subset_union_right
  refine (Machine.SafeDTot.conseq hsafe (fun O _ y hy => ?_) (fun _ _ => subset_rfl)).safeTot
  exact ⟨⟨O, hy.1⟩, fun _ => hd y.1 y.2 O hy.1⟩

theorem input_contract {μ : Mode} {N G : Type} (names : G → Finset A)
    (eval : N → G → (Std.thr A).Tr ((Std.model A).lab l)) (env : G → (Std.model A).env Γ)
    (pre : G → Set (Concurrent.Owned (Std.thr A))) (t : N)
    (ht : Native.Valid (Concurrent.interpret (.safety μ) names eval)
      (Native.contract pre t (fun g => L.at (env g)))) (g : G)
    (hd : μ = .tot → Discharged L (env g)) :
    Runs μ (names g) (eval t g) (entry (pre g)) (Machine.plus (postD L (env g) (Obs.obs ⊤ ∅))) := by
  have atInput := (Native.contract_iff ..).mp ht g
  cases μ
  · exact partial_contract fun h hp D hn hh =>
      atInput ((h, emp), Obs.obs ⊤ ∅) hp D hn ((part_support h).subset.trans hh)
  · exact total_contract (hd rfl) fun h hp D hn hh =>
      atInput ((h, emp), Obs.obs ⊤ ∅) hp D hn ((part_support h).subset.trans hh)
        ⊤ ∅ (Obs.allows_self _ _)

end Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire
