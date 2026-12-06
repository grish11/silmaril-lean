module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTreeReqExample

/-! # Regression: generator keys before and after a generic request

One pure generator `g`, a request `r` with nested reply `(() × ()) + unit`, a
request `s`, input `a`.

- `ga_weaken`: the key `g(a)` renamed along the pair reply's weakening is `g(a)`
  over the reply's slots `y, z, a`;
- **`dup_equiv`**: a repeated test of `g(a)` **after the nested reply**, below
  the test of `g(a)` before the request, resolves to the outer branch,
  derivably (pruning through the request's built body); the test of the
  **distinct** key `g(y)` on a reply atom stays;
- **`one_swap_not`**: **a changed reachable branch is rejected**: after the
  reply, a test of `g(y)` is not a test of `g(a)`. At the canonical fresh reply
  the reply atom `y` gets a fresh input code, so `g(y)`'s code differs from
  `g(a)`'s, and a test model answering them differently separates the runs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample

open LocallyNameless (Equiv Refinement)
open Reply (Γ₀)
open PreTest (tTheory TEff)
open PreGenExample (Lv N)
open PreTestShapeReplyExample (rtrg Δa shp)

local notation "T" => tTheory (G := Unit) (gsrc := fun _ => N)
  (gtrg := fun _ => PreProd.PTy.atom ()) (K := Bool) (P := fun _ => Lv) (src := fun _ => N)
  (trg := rtrg) (a₀ := ())
local notation "Ref" => Refinement TEff.pure Γ₀ (Ordered.caseTheory T) Δa

theorem ga_weaken : ga.rename (shp.weaken Δa) = ga' := ga_weaken_proof

theorem dup_equiv (l m : Lv) : Equiv TEff.pure Γ₀ Δa (tDup l m).term (tOne l m).term N :=
  dup_equiv_proof l m

theorem one_swap_not (l l' m m' : Lv) : ¬ Ref (tOne l m).term (tSwap l' m').term N :=
  one_swap_not_proof l l' m m'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample
