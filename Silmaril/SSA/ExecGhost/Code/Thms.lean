module

public import Silmaril.SSA.ExecGhost.Code.Defs
import Silmaril.Proofs.SSA.ExecGhost.Code

/-! # Decision 45 and S12 for guarded SSA graphs with ghost binders -/

public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W Sorts F C G H X : Type} {S : ActSig.{0}} {El : Sorts → Type}
  [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W] {exec : S.Kind → Prop}

theorem observe_attributes :
    Exec exec {.observe} ∧ ¬ Real ({.observe} : Set (Generator S)) := by
  simp [Exec, Real]

theorem flip_attributes :
    Real ({.action (flip S).kind} : Set (Generator (withFlip S))) ∧
      ¬ Exec (runnable exec) {.action (flip S).kind} :=
  ⟨by simp [Real], fun h => h _ rfl⟩

theorem thread_attributes (k : ThrKind) :
    Exec exec {.thread k} ∧ Real ({.thread k} : Set (Generator S)) := by
  simp [Exec, Real]

theorem forget_attach (k : ThrKind) (v : k.Arg 𝔸) (m : Marks F k) :
    ThrKind.forgetArg 𝔸 F k (attach k v m) = v :=
  Proofs.forget_attach k v m

/-- Erasure holds at every logical environment. The bound on consecutive
observations is derived from the block. Recursion uses the pinned dagger. -/
theorem graph_erases {r : Graph 𝔸 S El W F C G X} (he : Exec exec r.effect) (c : C) (g : G) :
    Erases (kinds exec) (Tree.forget (r.den (c, g))) (r.bare c) :=
  Proofs.graph_erases he c g

end SSA.ExecGhost
