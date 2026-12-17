module

public import Silmaril.SSA.RoundNames.Receipt.Cache.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundNames.Receipt.Cache.Fit

namespace SSA.Pool.RoundNames.Receipt.Cache.Proofs
open _root_.SSA Nom SepAlg Pool PoolTraces.History
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat

private def visible : Finset Nat := {0, 1, 2, 3}
variable {D : Finset Nat} {v : Val Nat}

private theorem reserve_visible : visible ⊆ reserve := by decide

private theorem invariant_names : supp invariant ⊆ visible := by
  refine supp_subset fun π fix => Std.Fml.ext ?_ rfl
  exact Std.Body.smul_eq_self _ (fun a ha => fix a ((show invariant.body.names ⊆ visible by decide) ha))

private theorem result_names : supp result ⊆ visible := by
  refine supp_subset fun π fix => Std.Fml.ext ?_ rfl
  exact Std.Body.smul_eq_self _ (fun a ha => fix a ((show result.body.names ⊆ visible by decide) ha))

public theorem cache_names (v : Val Nat) : supp (cache v) = insert 2 v.names := by
  change supp (Heap.single 2 v, (emp : Tok Nat Formula)) = _
  simp [supp_prod, Heap.supp_single, NomSepAlg.supp_emp, Val.supp_eq]

public theorem output_names (v : Val Nat) : supp (output v) = insert 3 v.names ∪ insert 1 (supp invariant) := by
  rw [part_W1 Heap.w1 _ _ _ (split v), key, supp_cell]
  change supp (Heap.single 3 v, (emp : Tok Nat Formula)) ∪ insert 1 (supp invariant) = _
  simp [supp_prod, Heap.supp_single, NomSepAlg.supp_emp, Val.supp_eq]

private theorem out_bound (hv : v.names ⊆ D) (sub : visible ⊆ D) : supp (output v) ⊆ D := by
  rw [output_names]
  exact Finset.union_subset (Finset.insert_subset (sub (by decide)) hv)
    (Finset.insert_subset (sub (by decide)) (invariant_names.trans sub))

private theorem table_names (hv : v.names ⊆ reserve) : Supports (↑reserve : Set Nat) (table v) := by
  have hr := supports_iff_supp.mpr (result_names.trans reserve_visible)
  have hi := supports_iff_supp.mpr (invariant_names.trans reserve_visible)
  have hc : supp (cache v) ⊆ reserve := by rw [cache_names]; exact Finset.insert_subset (by decide) hv
  refine Tbl.supports_lkIns (Tbl.supports_thIns Tbl.supports_nil (by simp [reserve]) ?_) (by simp [reserve]) ?_
  · intro π fix
    exact Prod.ext (hr π fix) rfl
  · intro π fix
    exact Prod.ext (hi π fix) (congrArg LockE.free (supports_iff_supp.mpr hc π fix))

public theorem start {E : Env Nat (Heap Nat) Formula PUnit} [MulAction (FinPerm Nat) E.Q] {q : E.Q}
    (hv : v.names ⊆ reserve) (named : E.Named reserve) (state : Supports (↑reserve : Set Nat) q) :
    Start E reserve (table v) 0 (output (.num 0)) (some result) q :=
  ⟨named, by decide, table_names hv, out_bound (by decide) reserve_visible,
    fun _ eq => Option.some.inj eq ▸ result_names.trans reserve_visible, state⟩

public theorem collector : PoolScripts.Visible collect reserve := by
  refine ⟨supports_iff_supp.mpr ?_, fun _ _ => Finset.empty_subset _, fun _ _ => Finset.empty_subset _, ?_, ?_⟩
  · change supp frame ⊆ reserve
    rw [frame, supp_hdl]
    exact Finset.insert_subset (by decide) (result_names.trans reserve_visible)
  · rintro _ rfl
    apply supports_iff_supp.mpr
    exact Finset.subset_union_right
  · rintro _ rfl
    apply MvLbl.supports_iff.mpr
    exact Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide)))
      Finset.subset_union_right

public theorem finish_support : Supports (↑D : Set Nat) finish := by
  intro π _
  rw [finish, Tree.smul_node]
  simp only [Tree.smul_bot]
  rfl

private theorem publish_perm (π : FinPerm Nat) (out : π 3 = 3) (v : Val Nat) :
    π • publish v = publish (π • v) := by
  rw [publish, Tree.smul_node]
  have f : π • finish = finish := finish_support (D := ∅) π (by simp)
  simp only [f]
  change Tree.node (⟨.inl (.inl Std.SEOpD16.write), (π 3, π • v)⟩ : (thrSigF Nat Formula sig).Act)
    (fun _ => finish) = _
  rw [out]; rfl

public theorem publish_support (out : 3 ∈ D) (val : v.names ⊆ D) : Supports (↑D : Set Nat) (publish v) := by
  intro π fix
  rw [publish_perm π (fix 3 out), supports_iff_supp.mpr (Val.supp_eq v ▸ val) π fix]

public theorem release_support (one : 1 ∈ D) (out : 3 ∈ D) (val : v.names ⊆ D) :
    Supports (↑D : Set Nat) (releaseN 1 (publish v)) := by
  intro π fix
  rw [Tree.smul_node]
  change releaseN (π 1) (π • publish v) = _
  rw [fix 1 one, publish_support out val π fix]

public theorem fetch_support (one : 1 ∈ D) (two : 2 ∈ D) (out : 3 ∈ D) :
    Supports (↑D : Set Nat) fetch := by
  apply supports_node_fun (sd := D) _ _ (Finset.Subset.refl _)
  · intro π fix
    change (⟨.inl (.inl Std.SEOpD16.read), π 2⟩ : (thrSigF Nat Formula sig).Act) = _
    rw [fix 2 two]
  · intro π fix b
    erw [Tree.smul_node]
    change releaseN (π 1) (π • publish b) = releaseN 1 (publish (π • b))
    erw [fix 1 one, publish_perm π (fix 3 out)]
    rfl

public theorem lookup_support (one : 1 ∈ D) (two : 2 ∈ D) (out : 3 ∈ D) :
    Supports (↑D : Set Nat) lookup := by
  intro π fix
  rw [lookup, Tree.smul_node]
  change acquireN (π 1) (π • fetch) = _
  rw [fix 1 one, fetch_support one two out π fix]

public theorem apart (v : Val Nat) : Apart 4 (initial v lookup) :=
  apart_one (s := visible) (by decide) (by decide) (lookup_support (by decide) (by decide) (by decide))
    (out_bound (by decide) (Finset.Subset.refl _)) (fun _ eq => Option.some.inj eq ▸ result_names)

end SSA.Pool.RoundNames.Receipt.Cache.Proofs
