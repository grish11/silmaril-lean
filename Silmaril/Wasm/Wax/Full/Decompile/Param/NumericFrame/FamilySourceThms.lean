module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyDefs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericFrame.CallThms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumericSource.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyCore
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.FamilyParse

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family

variable (fs : Family)

theorem agrees (a : Member) : CallAgreement a.frame fs.table (fs.entry a) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.agrees fs a

theorem readFunc_iff (hl : fs.length ≤ 2 ^ 32) {x i} (hi : fs[i]? = some x) (xs ws) :
    readFunc fs.core i = some (xs, ws) ↔ Body (fs.entry x.2) (.int x.2.frame.result) xs ws ∧
      Fold.flattenList xs = Fold.flattenList x.2.terms :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.readFunc_iff fs hl hi xs ws

theorem valid (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    Wasm.Validation.ModuleValid fs.core :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.valid fs hl hn h

/-- In this indexed and typed profile, distinct export strings are necessary and sufficient. -/
theorem valid_iff (hl : fs.length ≤ 2 ^ 32) (h : fs.Typed) :
    Wasm.Validation.ModuleValid fs.core ↔ (fs.map Prod.fst).Nodup :=
  ⟨Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.names_of_valid fs, fun hn => valid fs hl hn h⟩

theorem decompile (hl : fs.length ≤ 2 ^ 32) (hn : (fs.map Prod.fst).Nodup) (h : fs.Typed) :
    Convert.decompile fs.core = .ok fs.ast :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.decompile fs hl hn h

/-- Both ordinary parser entries recover the same located syntax. -/
theorem parse (h : fs.Typed) :
    ∃ s p, Render.render fs.ast = .ok s ∧ parseString s = .ok p ∧
      parseBytes s.toUTF8 = .ok p ∧ relocModule Loc.dummy p = fs.ast :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumericFrame.Many.parse fs h

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody.Family
