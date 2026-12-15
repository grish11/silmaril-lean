module

import Silmaril.Elf.CAbi.Header.Enum
import Silmaril.Prelude.CEnum.LayoutRep
import Silmaril.Prelude.LayoutRep.Scalar

/-! The optional integer selector resolves for the concrete ELF vocabulary. -/

open Silmaril CEnum Elf.CAbi.Header LayoutRep

example : Selector (tagModel (T := FileType) (layoutRep UInt16)) := inferInstance

example : (Selector.encode (M := tagModel (T := FileType) (layoutRep UInt16))
    FileType.rel).data = #[1, 0] := by decide +kernel
