module

public import Silmaril.SSA.FairPools.Ageing.Defs
import Silmaril.Proofs.SSA.FairPools.Ageing.Blocking
import Silmaril.Proofs.SSA.FairPools.Ageing.Strong

/-! # Scheduling on Neel Krishnaswami's blocking lock table -/

public section
universe u
namespace SSA.FairPools
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}

/-- Only a competing acquire can disable an eligible thread that is
not selected. A fresh fork cannot make the target of a join live again. -/
theorem Round.disables (r : Round M c i B d) (hn : j ≠ i)
    (he : j ∈ c.1.enabled) (hb : j ∉ d.1.enabled) :
    ∃ ℓ, Requests c.1 j ℓ ∧ Requests c.1 i ℓ :=
  Proofs.disabled r hn he hb

/-- Enabled-only ageing prevents even intermittent starvation on
arbitrarily growing source pools. It can fail on other availability traces. -/
theorem Aged.strong (r : Path M c p a) (ag : Aged p a) :
    Strong (fun n i => i ∈ (p n).1.enabled) a :=
  Proofs.aged_strong r ag

end SSA.FairPools
