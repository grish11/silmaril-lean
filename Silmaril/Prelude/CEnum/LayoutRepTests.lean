module

import Silmaril.Prelude.CEnum.LayoutRep
import Silmaril.Prelude.CEnum.Examples
import Silmaril.Prelude.LayoutRep.Scalar

/-! Check concrete isomorphisms and distinguish exact and conservative masks. -/

open Silmaril CEnum CEnum.Examples LayoutRep

example : LayoutIso (Closed (Step Empty)) Step.Tag := inferInstance
example : LayoutIso (Open Wide) UInt64 := inferInstance
example : LayoutIso (CFlags.Set OpenFlag) Int32 := inferInstance

example : True := by
  fail_if_success have _ : LayoutIso (Closed (Step Empty)) (Step Empty) := inferInstance
  trivial

example : (layoutOf (Open Wide)).toPair = (8, 8) := rfl
example : (layoutIn ScalarABI.Target.i386SysV (Closed Wide)).toPair = (8, 4) := rfl

def byte (v : Int8) : ByteArray := ⟨#[v.toUInt8]⟩

def octet : Fixed (Code SignedBit) (layoutOf SignedBit) :=
  .ofBytes _ byte (fun _ => rfl)

instance : Selector octet := ⟨byte, fun _ => rfl⟩

-- This word contains a known sign bit and an unknown bit.
def flags : CFlags.Set SignedBit := .ofInt (-126 : Int8)

example : (Selector.encode (M := flagModel octet) flags).data = #[0x82] := rfl
example : (tagModel octet).NoPadding := tag_noPadding octet (Model.ofBytes_noPadding _ _ _)

-- Every byte is marked but none is essential.
def widthOnly : Fixed (Code SignedBit) (layoutOf SignedBit) where
  valid _ b := b.size = 1
  mask _ _ := true
  nonempty c := ⟨byte c, rfl⟩
  size_eq h := h
  padding_irrel h eq _ := eq.trans h

theorem widthOnly_imprecise : ¬widthOnly.Precise := by
  intro h
  obtain ⟨a, b, ha, hs, _, hb⟩ := h (0 : Int8) 0 rfl
  exact hb (hs.trans ha)

example : ¬(openModel widthOnly).Precise :=
  fun h => widthOnly_imprecise ((open_precise_iff widthOnly).mp h)

example : ¬(flagModel widthOnly).Precise :=
  fun h => widthOnly_imprecise ((flag_precise_iff widthOnly).mp h)

-- The model determines the vocabulary even when the tag reduces to a
-- named payload tag or to an arm index shared by multiple unions.
example : Selector (tagModel (T := Step Empty) (layoutRep Int32)) := inferInstance

example {T : Type} (variant : T → Fin 2) (code : Fin 2 → UInt16)
    (index? : UInt16 → Option (Fin 2))
    (spec : ∀ c i, index? c = some i ↔ code i = c) :
    letI := ofDecoder variant code index? spec
    Selector (tagModel (T := T) (layoutRep UInt16)) := inferInstance
