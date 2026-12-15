module

public import Silmaril.Prelude.Target.Spelling.Thms
public import Silmaril.Prelude.ScalarABI.Thms

/-! # Scalar layout for compiler-specific targets -/

@[expose] public section
namespace Silmaril.Target

variable {T A : Type} {f g : Family}

/-- Use this key across families. The raw triple alone omits compiler identity. -/
abbrev key [IsTarget T] [InFamily T f] (t : T) : Family × Triple := (f, triple t)

theorem key_eq_iff (t : X86Linux f) (u : X86Linux g) :
    key t = key u ↔ f = g ∧ triple t = triple u := Prod.mk.injEq .. |>.to_iff

theorem ABIFamily.resolve_injective [IsTarget T] [∀ a : A, HasTarget a T] [ABIFamily T A] :
    Function.Injective (ABIFamily.resolve : T → A) := by
  intro x y h
  simpa only [ABIFamily.target_resolve] using congrArg (fun a : A => target a) h

/-- Fall back to the scalar table. Composite tags can derive layout from the full profile. -/
instance (priority := low) (p : ScalarProfile f) {τ : Type} [ABI.Aligned p.source.scalar τ] :
    ABI.Aligned p τ where
  size := ABI.size p.source.scalar
  alignment := ABI.alignment p.source.scalar
  positive := ABI.alignment_pos p.source.scalar

/-- Layout computed by the fallback agrees with the scalar table. -/
theorem ScalarProfile.layout_eq (p : ScalarProfile f) {τ : Type}
    [ABI.Aligned p.source.scalar τ] (tag : τ) :
    ABI.layout p tag = ABI.layout p.source.scalar tag := rfl

end Silmaril.Target
