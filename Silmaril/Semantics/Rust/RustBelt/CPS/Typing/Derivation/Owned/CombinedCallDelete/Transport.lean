module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CombinedCallDelete.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

/-! `ExtractInputs` has no lifetime conversion, borrowing, or product-split
constructor.  This relation selects the constructor-shaped fragment of
`LayoutExtract` that can be represented by one owned boxed slot and a retained
frame.  Its payload indices make the restriction explicit. -/
inductive OpenOwnedLayout (Γ : List VarSort) : Ty Γ → Layout → Prop where
  | unit : OpenOwnedLayout Γ (Ty.uninit 0) .unit
  | sumUnit : OpenOwnedLayout Γ (Ty.sum (.cons (Ty.uninit 0) .nil)) (.sum [.unit])

inductive BoxFrameShape (E : Edges Scope) (L : LocalLifetimes Scope)
    (path : LayoutPath Scope) (target source : Ty Scope)
    (targetLayout sourceLayout : Layout) :
    LayoutResources Scope → LayoutResources Scope → LayoutResources Scope → Prop where
  | box (sourcePayload : OpenOwnedLayout Scope source sourceLayout)
      (targetPayload : OpenOwnedLayout Scope target targetLayout)
      (sub : LayoutPointeeSubtype E L source target) (rest : LayoutResources Scope) :
      BoxFrameShape E L path target source targetLayout sourceLayout
        [path.hasty (.box target)] (path.hasty (.box source) :: rest) rest
  | further {focus entry : LayoutResource Scope} {T rest : LayoutResources Scope} :
      BoxFrameShape E L path target source targetLayout sourceLayout [focus] T rest →
      BoxFrameShape E L path target source targetLayout sourceLayout [focus] (entry :: T) (entry :: rest)

theorem BoxFrameShape.layout
    {E : Edges Scope} {L : LocalLifetimes Scope} {path : LayoutPath Scope}
    {target source : Ty Scope} {targetLayout sourceLayout : Layout}
    {input T rest : LayoutResources Scope}
    (shape : BoxFrameShape E L path target source targetLayout sourceLayout input T rest) :
    LayoutExtract E L input T rest := by
  cases shape with
  | box sourcePayload targetPayload sub rest =>
      exact OpenSort.LayoutIncl.frameRight rest
        (.owningSubtype (.box path source) (.box path target) sub)
  | further shape =>
      exact OpenSort.LayoutIncl.trans
        (.frameLeft [_] shape.layout) (.perm (.swap _ _ _))

def packedUnitType : Ty Scope := Ty.sum (.cons (Ty.uninit 0) .nil)

/-! The #7416 source payload is outside this bridge.  Its product/shared field
does not have an `OpenOwnedLayout` witness and therefore cannot be silently
transported into an owned `Contents` slot. -/
theorem subtype_payload_outside_owned_bridge :
    ¬ OpenOwnedLayout Scope sourceType (.sum [.unit]) := by
  intro payload
  cases payload

theorem packedUnitShape : BoxFrameShape external locals argumentPath packedUnitType packedUnitType
    (.sum [.unit]) (.sum [.unit])
    [argumentPath.hasty (.box packedUnitType)]
    (callable :: linear :: [argumentPath.hasty (.box packedUnitType)])
    [callable, linear] := by
  apply BoxFrameShape.further
  apply BoxFrameShape.further
  exact BoxFrameShape.box OpenOwnedLayout.sumUnit OpenOwnedLayout.sumUnit
    (.via (.plain packedUnitType) (.plain packedUnitType)
      (.refl (.plain packedUnitType))) _

theorem packed_unit_layout_extract :
    LayoutExtract external locals [argumentPath.hasty (.box packedUnitType)]
      (callable :: linear :: [argumentPath.hasty (.box packedUnitType)]) [callable, linear] :=
  packedUnitShape.layout

theorem BoxFrameShape.owned_unit
    (shape : BoxFrameShape external locals argumentPath packedUnitType packedUnitType
      (.sum [.unit]) (.sum [.unit])
      [argumentPath.hasty (.box packedUnitType)]
      (callable :: linear :: [argumentPath.hasty (.box packedUnitType)])
      [callable, linear]) :
    ExtractInputs
      [(.var "moveBox", .function (.fixed moveBoxSignature)),
       (.var "frame", .whole (.uninit 2)),
       (.var "arg", .whole (.initialized (.sum [.unit])))]
      [(.var "arg", .whole (.initialized (.sum [.unit])))]
      [(.var "moveBox", .function (.fixed moveBoxSignature)),
       (.var "frame", .whole (.uninit 2))] := by
  cases shape with
  | further shape =>
    cases shape with
    | further shape =>
      cases shape with
      | box sourcePayload targetPayload sub rest =>
        cases sourcePayload
        cases targetPayload
        change ExtractInputs
          [(.var "moveBox", .function (.fixed moveBoxSignature)),
           (.var "frame", .whole (.uninit 2)),
           (.var "arg", .whole (.initialized (.sum [.unit])))]
          [(.var "arg", .whole (.initialized (.sum [.unit])))]
          [(.var "moveBox", .function (.fixed moveBoxSignature)),
           (.var "frame", .whole (.uninit 2))]
        exact ExtractInputs.cons
          (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil

theorem packed_unit_owned_extract :
    ExtractInputs
      [(.var "moveBox", .function (.fixed moveBoxSignature)),
       (.var "frame", .whole (.uninit 2)),
       (.var "arg", .whole (.initialized (.sum [.unit])))]
      [(.var "arg", .whole (.initialized (.sum [.unit])))]
      [(.var "moveBox", .function (.fixed moveBoxSignature)),
       (.var "frame", .whole (.uninit 2))] :=
  BoxFrameShape.owned_unit packedUnitShape

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
