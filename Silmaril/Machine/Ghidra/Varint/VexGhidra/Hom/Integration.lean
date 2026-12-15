module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.ProjectionThms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.IndependentThms

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Integration

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

theorem normalized {src dst l B R a b is O p g r} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.Certified .withMemory l src.length src)
    (bridge : Blocks B R a b dst is l) (hp : B p) (hr : R g r)
    (left : Exit Fault Guest → O) (right : Exit Codec.Fault Codec.Regs → O)
    (agree : ∀ y z, Result R y z → left y = right z) (s : Codec.State) (o : O) :
    (∃ n, left (execute .withMemory src l n p g s) = o) ↔
    (∃ m, right (Codec.execute is l m p r s) = o) :=
  Proofs.normalized ok safe bridge hp hr left right agree s o

theorem normalizedCodec {src dst l is} (ok : Normalize.normalize src = some dst)
    (safe : Normalize.Certified .withMemory l src.length src)
    (tr : toCodec dst = some is ∨ toVex is = some dst)
    (p : Nat) (g : Guest) (s : Codec.State) (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe regs (execute .withMemory src l n p g s) = o) ↔
    (∃ m, Codec.execute is l m p (regs g) s = o) :=
  Proofs.normalizedCodec ok safe tr p g s o

theorem independentCalls {src dst l ps qs} (ok : NormalizeCalls.normalize src = some dst)
    (safe : NormalizeCalls.Certified l src.length src)
    (before : src.mapM Calls.decodeRaw = some ps)
    (after : dst.mapM Calls.decodeRaw = some qs)
    (s : Calls.Machine) (o : Except Calls.Error Calls.Machine) :
    (∃ n, Calls.Independent.execute l ps n s = o) ↔
    (∃ m, Calls.Independent.execute l qs m s = o) :=
  Proofs.independentCalls ok safe before after s o

theorem graphCodec {ctx fuel graph src out dst is}
    (ok : Graph.Projection.certify ctx fuel graph src = some (out,dst))
    (tr : toCodec dst = some is ∨ toVex is = some dst)
    (l : Codec.Layout) (p : Nat) (g : Guest) (s : Codec.State) (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe regs (execute .withMemory src l n p g s) = o) ↔
    (∃ m, Codec.execute is l m p (regs g) s = o) :=
  normalizedCodec (Graph.Projection.sound ok).2.1
    (Normalize.checked _ _ (Graph.Projection.sound ok).2.2.2.2.2) tr p g s o

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
