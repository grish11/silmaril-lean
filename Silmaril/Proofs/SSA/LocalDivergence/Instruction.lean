module

public import Silmaril.SSA.LocalDivergence.Orbits.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Frame

/-! Nominal outcomes of an unframed instruction classify its pool steps. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

variable {k : S.Kind} {v : S.Arg k}
  {κ : (thrSigF A F S).R ⟨.inl k, v⟩ → Tree (thrSigF A F S).R X}
  {p : Part A W F}

theorem base_outcome (hw : NomSepAlg.W1 A W) (hm : M.PersAct ⟨k, v⟩)
    (hk : Supports (↑D : Set A) σ) (hf : supp g ⊆ D)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    {O : Set (Res A (S.Ret k × W))} (ho : M.step ⟨k, v⟩ p.1 = some O)
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ b : S.Ret k, ∃ w : W, Res.mk B (b, w) ∈ O ∧
      D ∪ N = D ∪ supp (b, w) ∧ σ' = σ.setThr t (κ b) (w, p.2) := by
  obtain ⟨e, z, b, u, w, he, hj, ⟨_, ha, hr, hb, hz⟩, hw', rfl, rfl⟩ := h.base_inv ht
  have hdv : Disjoint B (supp (ActSig.Act.mk (S := S) k v)) := by
    apply Disjoint.mono_right _ hd
    exact supp_subset (fun π hπ => congrArg (ActSig.Act.mk k)
      (Tree.supports_node_arg (Cfg.supports_thr hk ht).2.1 π hπ))
  obtain ⟨_, ho', hm'⟩ := hm.move (by rw [ho]; exact Option.some_ne_none _)
    hj.1 ha hr hb hdv hz hw' (join_emp _) (join_emp _) (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  have eq := Option.some.inj (ho'.symm.trans ho)
  refine ⟨b, w, eq ▸ hm', ?_, rfl⟩
  have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  have hpart : σ.part g (.thr t) = p := Cfg.part_thr_of ht
  have hz' := (supports_whole hk hf (BigJoin.of_take hi he (hpart.symm ▸ hj))).1
  have heD := (Finset.union_subset_iff.mp ((hw _ _ _ hj.1) ▸ hz')).2
  rw [supp_prod, supp_prod, hw _ _ _ hw']
  ext i
  simp only [Finset.mem_union]
  grind

theorem outcome_orbit (hk : Supports (↑D : Set A) σ)
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    {b b' : S.Ret k} {w w' : W} {B' : Finset A}
    (he : Res.mk B (b, w) = Res.mk B' (b', w')) (hd : Disjoint B D) (hd' : Disjoint B' D) :
    ∃ π : FinPerm A, (∀ x ∈ D, π x = x) ∧
      (D ∪ supp (b, w)).map π.toEmbedding = D ∪ supp (b', w') ∧
      π • σ.setThr t (κ b) (w, p.2) = σ.setThr t (κ b') (w', p.2) := by
  obtain ⟨π, eq, fix, _⟩ := Res.exists_perm_of_mk_eq he D hd hd'
  obtain ⟨hid, hc, hp⟩ := Cfg.supports_thr hk ht
  refine ⟨π, fix, ?_, ?_⟩
  · rw [Finset.map_union, FinPerm.map_eq_of_fixes fix, map_supp, eq]
  obtain ⟨eb, ew⟩ := Prod.mk.inj eq
  have htok : π • p.2 = p.2 := congrArg Prod.snd ((supports_iff_supp.mpr hp) π fix)
  rw [Cfg.smul_setThr, hk π fix, fix _ hid, Tree.smul_sub_of_supports hc fix b]
  change σ.setThr t (κ (π • b)) (π • w, π • p.2) = _
  rw [eb, ew, htok]

end SSA.LocalDivergence.Proofs
