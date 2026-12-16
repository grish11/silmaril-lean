module

public import Silmaril.SSA.MergeRuns.Atomic.Defs
import Silmaril.Proofs.SSA.MergeRuns.Atomic

/-!
# Merging two actions even across infinite interference

Silmaril's extension of Neel Krishnaswami's room criterion to entire
threads with a common continuation. See `NOTICES/KrishnaswamiSSA`.
-/

public section
universe u
namespace SSA.MergeRuns
open Nom SepAlg Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W} {c d e : Tree S.R X} {h i k : W} {q r : E.Q}
  {D : Finset 𝔸} {x : Tree S.R X}

/-- Read off the residual and the preserved frame of an arbitrary step. -/
theorem Atom.next {B : Finset 𝔸} {g w v : W} (a : Atom M c h e k)
    (hj : Join h g w) (hs : M.Step c w B x v) :
    B = ∅ ∧ x = e ∧ Join k g v :=
  Proofs.atom_next a hj hs

/-- Add the configuration before the action to a persistent invariant for its suffix. -/
theorem Atom.persInv {J : Tree S.R X → W → Prop} (a : Atom M c h e k) (hj : M.PersInv J) (he : J e k) :
    M.PersInv (fun d i => (d = c ∧ i = h) ∨ J d i) :=
  Proofs.atom_persInv a hj he

/-- Delete the intermediate part for all observations, including a run that
waits there forever. Endpoint names are known so the waits can be moved. -/
theorem Atom.drop (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (hh : supp h ⊆ D) (hk : supp k ⊆ D)
    (hf : E.Fits h q) :
    (∀ ob, M.AShow E D c h q ob → M.AShow E D d h q ob) ∧
      (∀ r, FaultAt M E D c h q r → FaultAt M E D d h q r) :=
  Proofs.atom_drop a b s le hh hk hf

/-- Insert both steps at the same environment state. No name bound on the parts
is needed in this direction. -/
theorem Atom.insert (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (ge : room h ∩ room k ⊆ room i) (hf : E.Fits h q) :
    (∀ ob, M.AShow E D d h q ob → M.AShow E D c h q ob) ∧
      (∀ r, FaultAt M E D d h q r → FaultAt M E D c h q r) :=
  Proofs.atom_insert a b s ge hf

/-- Both room conditions give the original moving-frame agreement.
The two directional theorems also compare reachable faults, outside `AgreeNom`. -/
theorem Atom.agreeNom (a : Atom M c h x i) (b : Atom M x i e k) (s : Atom M d h e k)
    (le : room i ⊆ room h ∨ room i ⊆ room k) (ge : room h ∩ room k ⊆ room i)
    (hh : supp h ⊆ D) (hk : supp k ⊆ D) : M.AgreeNom D c d h :=
  Proofs.atom_agreeNom a b s le ge hh hk

end SSA.MergeRuns
