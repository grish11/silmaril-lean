module

public import Silmaril.Cerberus.Bmc.PwTCell.Thms
public import Silmaril.Cerberus.Bmc.ConcreteRC11.V2.Thms

/-! # Typed byte accesses for the single-cell comparison -/

public section

namespace Silmaril.Cerberus.Bmc.PwTCell

open Machine.MemInterface.V2 (Config Cmd MemRequest ReadResult)
open ConcreteRC11.V2 (OrdinaryCompletion)

/-- The same address and space are used for both commands. The caller supplies
the ordinary-access gate, the read reply and the identification with the cell.
The relaxed annotation is chosen here. No transition follows from these inputs. -/
theorem v2_pair {cfg : Config} {ordinary : Cmd cfg → Bool}
    (req : MemRequest 1 0 cfg.addrSize cfg.addrSpace cfg.memAcc) (readKind : cfg.memAcc)
    (data : Fin 1 → UInt8) (reply : ReadResult 1 0)
    (hw : ordinary (.write 1 0 req data Fin.elim0) = true)
    (hr : ordinary (.read 1 0 { req with accessKind := readKind }) = true)
    (fenceProj : cfg.barrier → ConcreteRC11.Order) (i : Byte) (k : Fin 3) :
    let w : OrdinaryCompletion cfg ordinary :=
      ⟨.write 1 0 req data Fin.elim0, (), hw, .relaxed, fenceProj⟩
    let l : OrdinaryCompletion cfg ordinary :=
      ⟨.read 1 0 { req with accessKind := readKind }, reply, hr, .relaxed, fenceProj⟩
    let v := (data 0).toFin
    let r := (reply.bytes 0).toFin
    let c := candidate i v r k
    w.event (.ordinary thread.val) = c.event 1 ∧
    l.event (.ordinary thread.val) = c.event 2 ∧
    (verdict i v r k = some .accepted ↔ k = 1 ∧ r = v) :=
  ⟨rfl, rfl, accepted_iff ..⟩

end Silmaril.Cerberus.Bmc.PwTCell
