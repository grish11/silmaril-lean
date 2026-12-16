module

public import Silmaril.Proofs.SSA.PowersetFlowcharts.Classify

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetComparison
open Silmaril.Relational.UB

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
  {L M E N : S.LTy} {Γ : Ctx S} {P : S.CTy} {γ : C.Env Γ} {x : C.Arg P}

variable {U : Set H} {Q : Post H (C.Exit L)} {F : Set S.EOp}
  {t s : LTm S Γ L P}

omit [SepAlg H] in
theorem probe_fixed (C : Spec H S) (F : Set S.EOp) :
    ∀ f ∉ F, probe C F f = C.impl.eop f := fun _ h => ite_eq_right h

theorem top_empty {X : Type} {R : Post H X}
    (h : Triple U (⊤ : Beh H X) R) : U = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun w hw => Catastrophic.wp_top (h hw emp w (join_emp w))

theorem probe_valid_iff (C : Spec H S) (F : Set S.EOp) :
    (replace C (probe C F)).Valid ↔
      C.Valid ∧ ∀ f ∈ F, ∀ z i, (C.contract f z).pre i = ∅ := by
  constructor
  · intro v
    have empty : ∀ f ∈ F, ∀ z i, (C.contract f z).pre i = ∅ := by
      intro f hf z i
      have h : Triple ((C.contract f z).pre i) (probe C F f z) ((C.contract f z).post i) := v f z i
      rw [show probe C F f = fun _ => ⊤ from ite_eq_left hf] at h
      exact top_empty h
    refine ⟨fun f z i => ?_, empty⟩
    by_cases hf : f ∈ F
    · rw [empty f hf z i]
      exact Set.empty_subset _
    · rw [← probe_fixed C F f hf]
      exact v f z i
  · rintro ⟨v, e⟩ f z i
    change Triple ((C.contract f z).pre i) (probe C F f z) ((C.contract f z).post i)
    by_cases hf : f ∈ F
    · rw [e f hf z i]
      exact Set.empty_subset _
    · rw [probe_fixed C F f hf]
      exact v f z i

omit [SepAlg H] in
theorem quiet_inj {X : Type} (w : H) {o p : Option X} (h : quiet o w = quiet p w) :
    o = p := by
  have e (q : X → Prop) := congrArg (Catastrophic.wp (fun y : X × H => q y.1)) h
  cases o <;> cases p
  · rfl
  · simpa [quiet, ret] using e (fun _ => False)
  · simpa [quiet, ret] using e (fun _ => False)
  · rename_i y z
    have k := e (fun x => y = x)
    simpa [quiet, ret] using k

theorem normal_typed {o : Option (C.Exit L)} (h : Triple U (quiet o) Q) :
    (normal C γ o).der U Q := by
  cases o with
  | none => exact spin_typed
  | some y =>
    apply Spec.Der.conseq .stoup _ le_rfl
    intro w hw
    obtain ⟨u, hu, j⟩ := (Catastrophic.wp_pure _).mp (h hw emp w (join_emp w))
    have e : u = w := join_func (join_emp u) j
    exact e ▸ hu

theorem normalizes (ht : Spec.uses t ⊆ F) (hu : U.Nonempty)
    (hv : Triple U (read C (probe C F) t γ x) Q) :
    ∃ o, (∀ a, read C a t γ x = quiet o) ∧
      C.EqDer C.noSchemas false true ⟨t, γ, x⟩ (normal C γ o) U Q := by
  rcases classify C t ht γ x with f | ⟨o, e, r⟩
  · rw [f] at hv
    exact (hu.ne_empty (top_empty hv)).elim
  · rw [e] at hv
    exact ⟨o, e, r.direct.run (normal_typed hv)⟩

theorem at_probe (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (hv : Equal U (read C (probe C F) t γ x) (read C (probe C F) s γ x) Q) :
    (∀ a, Equal U (read C a t γ x) (read C a s γ x) Q) ∧
      C.EqDer C.noSchemas false true ⟨t, γ, x⟩ ⟨s, γ, x⟩ U Q := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact ⟨fun _ => ⟨Set.empty_subset _, Set.empty_subset _, fun _ h => h.elim⟩,
      .cover fun _ h => h.elim⟩
  obtain ⟨o, e, p⟩ := normalizes ht hu hv.1
  obtain ⟨o', f, q⟩ := normalizes hs hu hv.2.1
  obtain ⟨w, hw⟩ := hu
  rw [e, f] at hv
  have k := quiet_inj w (hv.2.2 w hw emp w (join_emp w))
  subst o'
  exact ⟨fun a => by rw [e, f]; exact hv, .trans p (.symm q)⟩

variable {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}

theorem universal_iff_probe (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F) :
    Universal C F t s W R ↔ ∀ γ x,
      Equal (W γ x) (read C (probe C F) t γ x) (read C (probe C F) s γ x) (R γ) :=
  ⟨fun h => h _ (probe_fixed C F), fun h a _ γ x => (at_probe ht hs (h γ x)).1 a⟩

theorem universal_proves (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (h : Universal C F t s W R) : C.Proves C.noSchemas false t s W R :=
  fun γ x => (at_probe ht hs (h _ (probe_fixed C F) γ x)).2

theorem complete (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (ok : (replace C (probe C F)).Valid) :
    C.Proves C.noSchemas false t s W R ↔ Universal C F t s W R := by
  refine ⟨fun d => (universal_iff_probe ht hs).mpr ?_, universal_proves ht hs⟩
  have m : (replace C (probe C F)).Models (transport (probe C F) C.noSchemas) := by
    rintro _ _ _ _ ⟨_, _, h, _⟩
    exact h.elim
  exact fun γ x => Spec.eqder_sound ok m (change_model (probe C F) (d γ x))

private theorem back_edge (a : Actions C) (k : Lbl S Γ L E) (z : C.Exit M) :
    read C a (.fix k (.snd .stoup)) γ z = ⊥ := by
  let body : C.Exit M → Beh H (C.Exit E ⊕ C.Exit M) := fun x => ret (.inr x)
  have e : read C a (.fix k (.snd .stoup)) γ z = seq (dagger body z) (read C a k γ) :=
    congrArg Prod.fst (Spec.eval_fix (C := replace C a) (γ := env a γ) k (.snd .stoup) z)
  have h : dagger body ≤ ⊥ := dagger_le _ _ fun y => by
    simp only [body, ret_seq, Sum.elim_inr, le_refl]
  rw [e, bot_unique (h z), bot_seq]

theorem unused_exits (k : Lbl S Γ L E) (j : Lbl S Γ L N) (U : C.Refine Γ (.lab M)) :
    C.Proves C.noSchemas false (.fix k (.snd .stoup)) (.fix j (.snd .stoup)) U R := by
  apply universal_proves (F := Set.univ) (Set.subset_univ _) (Set.subset_univ _)
  intro a _ γ x
  rw [back_edge, back_edge]
  have h : Triple (U γ x) ⊥ (R γ) := fun _ _ _ _ _ => Catastrophic.wp_bot
  exact ⟨h, h, fun _ _ _ _ _ => rfl⟩

end Silmaril.SSA.PowersetFlowcharts.Proofs
