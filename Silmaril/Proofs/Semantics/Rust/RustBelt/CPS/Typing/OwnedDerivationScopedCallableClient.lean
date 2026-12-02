module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ScopedCallableClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.ScopedCallableClient Lifetime

private theorem identity_body (contract : RecursiveCallable 1) (selected : Vector Lft contract.binders)
    (call : Lft) :
    let sig := (SignatureScheme.recursiveCallable contract).instantiate selected
    Body "ret" [(call, [])] ["ret", "input"] (argumentContext #v["input"] sig.slots)
      (.app (.var "ret") [.var "input"]) [] [(call, [])] sig.result (sig.external call) := by
  dsimp
  apply Body.returnBox (by decide) (by decide)
  apply Extract.perm (hasty := rfl)
  simp [SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]

theorem derived : MainDerivation "return" body := by
  intro outer
  unfold body identity
  apply Body.newLifetime [outer]
  intro inner
  let L : LocalCtx := [(inner, [outer]), (outer, [])]
  let contract := signature outer
  let scheme : FunctionScheme 1 := .recursiveCallable contract
  let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
  let indirect : Expr × Slot := (.var "indirect", .function scheme)
  let arg : Expr × Slot := (.var "argumentBox", .whole (.recursiveCallable contract))
  apply Body.new (n := 2) (by decide)
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide) (identity_body contract)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.recursiveCallable contract) (by decide) (by decide) (.refl _)
  apply Body.unpackValue (.recursiveCallable contract) (by decide) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide) (identity_body contract)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.recursiveCallable contract) (by decide) (by decide) (.refl _)
  apply Body.letCall (rest := [indirect, frame]) scheme #v[inner] #v["argumentBox"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (List.mem_cons_of_mem _ List.mem_cons_self)
  · change ∀ κ ∈ L.map Prod.fst, CallLifetime L κ []
    have outerLive : CallLifetime L outer [] := .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    intro κ member
    have hit : κ = inner ∨ κ = outer := by simpa [L] using member
    rcases hit with rfl | rfl
    · exact .fromParents List.mem_cons_self (by simp [outerLive])
    · exact outerLive
  · change ([] : List Lft) ⊆ L.map Prod.fst
    exact List.nil_subset _
  · have edge : contract.declaredAt #v[inner] = [(inner, outer)] := by
      exact (RecursiveCallable.declaredAt_eq (signature outer) #v[inner]).trans rfl
    intro pair member
    change pair ∈ contract.declaredAt #v[inner] at member
    rw [edge] at member
    rcases List.mem_singleton.mp member with rfl
    exact .localParent List.mem_cons_self List.mem_cons_self
  · have take : ExtractInputs [arg, indirect, frame] [arg] [indirect, frame] :=
      .cons (.perm (.refl _)) .nil
    simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext, arg]
      using take
  · unfold finish
    apply Body.delete (ty := .recursiveCallable contract) (by decide) (.perm (.refl _))
    apply Body.endLifetime
    apply Body.forgetFunction (p := .var "indirect") (scheme := scheme) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient
