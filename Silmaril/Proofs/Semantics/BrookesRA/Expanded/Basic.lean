module

public import Silmaril.Semantics.BrookesRA.Expanded.Defs
import Silmaril.Semantics.BrookesRA.Derivation.Thms

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Expanded.Proofs

open Publication
attribute [local instance] byte_countable
variable {L V Γ X Y : Type} {M : Model} {n : Nat}

theorem literal_hits (m : M.hasConcrete) {μ : Memory L V} {a : View L}
    (w : WellFormed μ) (d : down a μ) (i : Fin n) (γ : Γ) :
    Hits (literal (M := M) i γ) a μ a μ (tag i) := by
  exact bind_hits m (ret_hits w d (tag i).2) (ret_hits w d (tag i))

/-- Replace a returned constant in a bind by the corresponding label.
Replay only valid rewrites in the same profile after constructing the
idle seed by mumbling the payload and injection transitions. -/
theorem replace_literal (m : M.hasConcrete) (i : Fin n) (γ : Γ) (x : X)
    {f : X → Behavior L V M Y} {g : Label n → Behavior L V M Y}
    (h : included (f x) (g (tag i))) :
    included (bind (ret x) f) (bind (literal i γ) g) := by
  intro u y hu
  obtain ⟨s, t, z, hs, ht, comp⟩ := Derivation.bind_iff.mp hu
  have lift : z = x ∧ (literal (M := M) i γ).accepts s (tag i) := by
    apply close_least (Q := fun r => z = x ∧ (literal (M := M) i γ).accepts r (tag i)) _ _ hs
    · rintro _ valid ⟨eq, a, μ, rfl⟩
      exact ⟨eq, literal_hits m (valid.steps (μ, μ) (by simp [idle])).1 valid.initial i γ⟩
    · exact fun _ _ k r v => ⟨k.1, (literal i γ).stable k.2 r v⟩
  rw [lift.1] at ht
  exact Derivation.bind_iff.mpr ⟨s, t, tag i, lift.2, h t y ht, comp⟩

/-- One-way inclusion of all open traces, with no neutrality assumption. -/
theorem publication_included (m : M.hasConcrete) (v : UInt8) :
    included (Publication.race M v ()) (Expanded.race M v ()) := by
  apply parallel_mono
  · refine replace_literal m (0 : Fin 1) () () ?_
    refine replace_literal m v.toFin () v ?_
    exact fun _ _ h => h
  · refine replace_literal m (0 : Fin 1) () () ?_
    exact fun _ _ h => h

theorem published (m : M.hasConcrete) (v : UInt8) :
    Hits (Expanded.race M v ()) zero start one (finish v) ((), v) := by
  exact publication_included m v _ _ (Publication.published m v)

theorem stale (m : M.hasConcrete) (v : UInt8) :
    Hits (Expanded.race M v ()) zero start one (finish v) ((), 0) := by
  exact publication_included m v _ _ (Publication.stale m v)

end Silmaril.Semantics.BrookesRA.Expanded.Proofs
