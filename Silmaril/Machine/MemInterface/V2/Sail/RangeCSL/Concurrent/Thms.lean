module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {V : Type} (fresh : BitVec 8 → V) (policy : Bulk.Policy)
variable {h f w : Resource V} {c : Bulk.Call}

theorem support_heap (w : Resource V) : supp (𝔸 := Nat) w = ∅ :=
  Proofs.support_heap w

theorem support_reply (r : Bulk.Outcome) : supp (𝔸 := Nat) r = ∅ :=
  Proofs.support_reply r

theorem support_result (o : Res Nat (Bulk.Outcome × Resource V)) :
    supp (𝔸 := Nat) o = ∅ :=
  Proofs.support_result o

theorem w1 : NomSepAlg.W1 Nat (Resource V) :=
  Proofs.w1

theorem noInvent : (machine fresh policy).NoInvent :=
  Proofs.noInvent fresh policy

theorem equivariant : (machine fresh policy).Equivariant :=
  Proofs.equivariant fresh policy

theorem success (ok : Bulk.Allowed policy c) (owns : OwnsCall w c) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w =
      some {Res.mk ∅ (Bulk.Outcome.ok c.dst, after fresh c w)} :=
  Proofs.success fresh policy ok owns

theorem domain (c : Bulk.Call) (w : Resource V) :
    (machine fresh policy).step ⟨Action.bulk, c⟩ w ≠ none ↔
      Bulk.Allowed policy c ∧ OwnsCall w c :=
  Proofs.domain fresh policy c w

theorem localAct : ∀ a, (machine fresh policy).LocalAct a :=
  Proofs.localAct fresh policy

theorem spec_valid : (spec fresh policy).Valid False :=
  Proofs.spec_valid fresh policy

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Concurrent
