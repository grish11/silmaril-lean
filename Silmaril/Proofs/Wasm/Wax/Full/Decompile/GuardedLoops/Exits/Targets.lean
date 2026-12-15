module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits

theorem inStack {x ns i} (v : Visible x ns i) : x ∈ ns ∧ i < ns.length := by
  induction v <;> simp_all

theorem scopedArm {ns p bs} (a : Arm ns p bs) : Scoped ns.length p := by
  induction a with
  | step => trivial
  | exit _ v => exact (inStack v).2
  | before _ v ne _ ih => exact ⟨(inStack v).2, ne, ih⟩
  | op _ _ _ ih => exact ih
  | bare _ _ _ iq ip | nest _ _ _ _ _ iq ip => exact ⟨iq, ip⟩

theorem scopeRoot {w : Root} {nm p bs} (a : Arm (w.names nm) p bs) : Scoped w.arity p := by
  cases w <;> exact scopedArm a

theorem lookupDepth {ns ls x i} (v : Visible x ns i) (f : Frames ns ls) :
    ls.idxOf? (some x) = some (jump i) := by
  induction v generalizing ls with
  | here =>
    cases f with
    | push _ y hy _ =>
      have h : y ≠ x := fun eq => hy (by simp [eq])
      simp [List.idxOf?_cons, h, jump]
  | there ne v ih =>
    cases f with
    | push _ y hy g =>
      have h : y ≠ x := fun eq => hy (by simp [eq, (inStack v).1])
      simp [List.idxOf?_cons, h, ne, ih g, jump]; omega

theorem stackDepth {t ns ls} (h : Stack t ns ls) {x i} (v : Visible x ns i) :
    ls.idxOf? (some x) = some (t.distance i) := by
  induction h generalizing i with
  | base f => exact lookupDepth v f
  | bare y fresh _ ih =>
    have ne : y ≠ x := fun eq => fresh (eq ▸ (inStack v).1)
    simp [List.idxOf?_cons, ne, ih v, Trail.distance]
  | wrapped z y fresh _ ih =>
    have ne : y ≠ x := fun eq => fresh (eq ▸ (inStack v).1)
    cases v with
    | here => simp [List.idxOf?_cons, ne, Trail.distance]
    | there diff g => simp [List.idxOf?_cons, ne, diff, ih g, Trail.distance]

theorem bareTargets {α t n} {ls : List (List α)} (s : Targets t n ls) :
    Targets (.bare t) n ([] :: [] :: ls) :=
  fun i h => s i h

theorem wrappedTargets {α t n} {ls : List (List α)} (s : Targets t n ls) :
    Targets (.wrapped t) (n + 1) ([] :: [] :: [] :: ls) := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => exact s i (by omega)

theorem firstBinding (x : String) (ns : List String) (i : Nat) :
    Visible x ns i ↔ ns.idxOf? x = some i := by
  constructor
  · intro h
    induction h <;> simp_all [List.idxOf?_cons]
  · induction ns generalizing i with
    | nil => simp
    | cons y ns ih =>
      by_cases eq : y = x
      · subst y
        simp only [List.idxOf?_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        rintro rfl
        exact .here ns
      · simp [List.idxOf?_cons, eq, Option.map_eq_some_iff]
        intro k h eqk
        subst i
        exact .there eq (ih k h)

theorem pushVoid {α} {n : Nat} {ls : List (List α)} (s : Voids n ls) :
    Voids (n + 1) ([] :: [] :: [] :: ls) := by
  intro i h
  cases i with
  | zero => rfl
  | succ i =>
    rw [Trail.distance, show jump (i + 1) = jump i + 3 by unfold jump; omega]
    exact s i (by omega)

theorem initialVoid {α} : Voids 1 ([[], [], [], []] : List (List α)) :=
  pushVoid (fun _ h => (Nat.not_lt_zero _ h).elim)

@[expose] def outerVoids {α} : Root → List (List α)
  | .wrapped => [[], []]
  | .bare => [[]]

theorem rootVoids {α} (w : Root) : Voids w.arity ([] :: [] :: outerVoids (α := α) w) := by
  cases w
  · exact initialVoid
  · exact fun _ h => (Nat.not_lt_zero _ h).elim

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
