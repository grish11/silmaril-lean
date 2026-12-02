module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProjectionClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS
open Typing OwnedDerivation OwnedDerivation.ProjectionClient

private theorem project_field_derived (κ call : Lifetime.Lft) :
    Body "calleeReturn" [(call, [])] ["calleeReturn", "input"]
      [(.var "input", .whole (.unique κ (.product fields)))] projectField []
      [(call, [])] (.unique κ tagged) ((scheme.instantiate #v[κ]).external call) := by
  unfold projectField
  apply Body.unpackUnique (κ := κ) (ty := .product fields) (by decide) (by decide) (.perm (.refl _))
  apply Body.letpath (slot := .unique κ tagged) (by decide) (.offset (.var (by decide)))
  · apply Extract.splitUniqueProduct (p := .var "product") (fields := fields) (.refl _)
    exact List.perm_middle (l₁ := [_, _]) (l₂ := [])
  · apply Body.releaseUnique (p := productOffsetPath (.var "product") 0) (κ := κ) (ty := first)
      (.perm (.swap _ _ _))
    apply Body.releaseUnique (p := productOffsetPath (.var "product") 1) (κ := κ) (ty := .unit)
      (.perm (.swap _ _ _))
    apply Body.packUnique (κ := κ) (ty := tagged) (by decide) (by decide) (.swap _ _ _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private abbrev owner : Expr := .var "owner"
private abbrev fn : Expr × Slot := (.var "project", .function scheme)
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 3))
private abbrev scope : List String := ["owner", "frame", "project", "return"]

private theorem borrow_and_call_derived (parent : Lifetime.Lft) :
    Body "return" [(parent, [])] scope
      [(owner, .whole (.initialized (.product fields))), frame, fn] borrowAndCall := by
  unfold borrowAndCall
  apply Body.newLifetime []
  intro κ
  let blocked : Expr × Slot := (owner, .blockedBox κ (.product fields))
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (p := owner) (κ := κ) (.var (by decide)) (.perm (.swap _ _ _))
  apply Body.packUnique (κ := κ) (ty := .product fields) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  have live : CallLifetime [(κ, []), (parent, [])] κ := .fromParents List.mem_cons_self (by simp)
  apply Body.letCall (rest := [blocked, frame, fn]) scheme #v[κ] #v["arg"]
    (by decide) (by decide) (by decide) (by decide) (by simp [scope]) (by simp [fn])
  · intro k found
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at found
    rcases found with rfl | rfl
    · exact live
    · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  · simp [scheme, FunctionScheme.instantiate, FunctionSignature.borrowLifetimes, FunctionArgument.mapLifetime,
      LifetimeRef.resolve, FunctionArgument.lifetime]
  · have take : ExtractInputs
          [(.var "arg", .whole (.unique κ (.product fields))), blocked, frame, fn]
          [(.var "arg", .whole (.unique κ (.product fields)))] [blocked, frame, fn] :=
        .cons (.perm (.refl _)) .nil
    simpa [scheme, FunctionScheme.instantiate, FunctionArgument.mapLifetime, LifetimeRef.resolve,
      FunctionSignature.slots, FunctionArgument.contents, argumentContext] using take
  · unfold inspectResult
    apply Body.unpackUnique (κ := κ) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := κ) (variants := [.unit]) [cleanup]
      (.var (by decide)) live (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := κ) (.perm (.refl _))
      unfold cleanup
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, blocked, frame, fn]
      apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "project") (scheme := scheme) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp at lookup

private theorem init_fields_derived (parent : Lifetime.Lft) :
    Body "return" [(parent, [])] scope (caseParts owner 2 inputVariants .unit ++ [frame, fn]) initFields := by
  unfold initFields
  apply Body.sumUnitSlice (p := productOffsetPath owner 0) (n := 2) (variants := [.unit, .unit]) (tag := 1)
    (.offset (.var (by decide))) rfl (.perm (.refl _))
  apply Body.sumUnitSlice (p := productOffsetPath owner 1) (n := 2) (variants := [.unit]) (tag := 0)
    (.offset (.var (by decide))) rfl
  · exact .perm (List.perm_middle (l₁ := [_, _]) (l₂ := [frame, fn]))
  refine Body.productContext (ProductContext.merge (p := owner)
    (owner := .whole (.initialized (.product fields))) (fields := fields) (frame := [frame, fn])
    rfl (by simp [fields]) ?_) ?_
  · exact (List.perm_middle (l₁ := [_, _]) (l₂ := [frame, fn])).symm
  · exact borrow_and_call_derived parent

theorem projected_call_derived : MainDerivation "return" projectedCallBody := by
  intro parent
  unfold projectedCallBody
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide)
  · intro selected call
    change Vector Lifetime.Lft 1 at selected
    simpa [scheme, FunctionScheme.instantiate, FunctionArgument.mapLifetime, LifetimeRef.resolve,
      FunctionSignature.slots, FunctionArgument.contents, argumentContext, FunctionSignature.external,
      FunctionSignature.borrowLifetimes, FunctionArgument.lifetime] using project_field_derived selected[0] call
  · apply Body.new (n := 3) (by decide)
    apply Body.new (n := 2) (by decide)
    apply Body.sumUnit (variants := inputVariants) (tag := 0) (by decide) rfl (.refl _)
    apply Body.caseOwn (variants := inputVariants) [(_, .split), (_, .whole)]
      (.var (by decide)) rfl (.perm (.refl _)) rfl
    intro i payload e mode lookup arm
    cases i with
    | zero =>
      have same : payload = .unit := (Option.some.inj lookup).symm
      subst payload
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      exact init_fields_derived parent
    | succ i =>
      cases i with
      | zero =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
        apply Body.delete (ty := .initialized (.sum inputVariants)) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
        apply Body.forgetFunction (p := .var "project") (scheme := scheme) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp [inputVariants] at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
