module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Congruence
public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Names

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

open Chains.Proofs (added)

-- A derivation that moves one of the cells of s to the front. The
-- test is pure. It restricts the data arguments, never the owned heap.
structure Branch (s : R N Γ A) (v : V Γ) where
  tail : R N (X :: Γ) A
  chain : Chain tail
  test : (model N).env Γ → Prop
  stable : ∀ (π : FinPerm N) γ, test γ → test (π • γ)
  eqn : EqTop (.pure test stable) s (.op .alloc v tail)

variable {s : R N (X :: Γ) A} (hs : Chain s) (z v : V Γ)

@[expose] noncomputable def head : Branch (.op .alloc z s) v where
  tail := s
  chain := hs
  test γ := (model N).val z γ = (model N).val v γ
  stable π γ he := by rw [(model N).val_smul, (model N).val_smul, he]
  eqn := by
    refine change_value hs ?_
    rintro _ ⟨_, h⟩; exact h

theorem added_fresh {P : Assn (model N) Γ} {x : N} {γ : (model N).env Γ} {w : Heap N}
    (h : w ∈ (added v P).sat (γ, x)) : (P.sat γ).Nonempty ∧ x ∉ supp γ := by
  obtain ⟨⟨_, g, _, hg, _⟩, hf⟩ := h
  change Disjoint (supp (𝔸 := N) x) (supp γ) at hf
  rw [supp_name, Finset.disjoint_singleton_left] at hf
  exact ⟨⟨g, hg⟩, hf⟩

variable (b : Branch s v.wk)

@[expose] noncomputable def later : Branch (.op .alloc z s) v where
  tail := .op .alloc z.wk (b.tail.ren Ren.swap)
  chain := .alloc _ (Chains.chain_ren b.chain Ren.swap)
  test γ := ∃ y : N, y ∉ supp γ ∧ b.test (γ, y)
  stable π γ h := by
    obtain ⟨y, hy, hh⟩ := h
    refine ⟨π y, ?_, b.stable π _ hh⟩
    rw [supp_smul, FinPerm.mem_map]
    simpa using hy
  eqn := by
    refine .transReg (cong z hs (.alloc v.wk b.chain) (b.eqn.conseqEq ?_)) (swap z v b.chain)
    rintro ⟨γ, x⟩ w hw
    obtain ⟨⟨_, y, hy, hh⟩, hx⟩ := added_fresh z hw
    have h := b.stable (FinPerm.swap y x) (γ, y) hh
    rwa [move_fresh hy hx] at h

end SSA.TypedCompleteness.ChainEquations.Proofs
