module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Traits.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Aggregate.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.PointerTraits.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
open Iris Iris.BI Packed Shared

variable {GF : BundledGFunctors} [TypeG GF]
variable {Γ : List VarSort}

private theorem layout_trait (trait : Trait) (layout : FracturedCopyLayout GF)
    (send : Send (packPointee (copyLayoutSharing layout) layout.size layout.own_size)) :
    trait.holds (packPointee (copyLayoutSharing layout) layout.size layout.own_size) := by
  cases trait
  · exact packed_copy_of_layout layout
  · exact send
  · exact ty_of_st_sync layout send

private theorem function_trait {A : Type} {n : Nat} (trait : Trait)
    (fp : A → FunctionParams GF n) : trait.holds (packedFunction fp) := by
  unfold packedFunction
  exact layout_trait trait _ (fun _ _ _ => .rfl)

private theorem product_trait (trait : Trait) (types : List (PackedType GF))
    (components : ∀ ty ∈ types, trait.holds ty) : trait.holds (packedProduct types) := by
  cases trait
  · exact product_copy types components
  · exact product_send types components
  · exact product_sync types components

private theorem sum_trait (trait : Trait) (types : List (PackedType GF))
    (variants : ∀ ty ∈ types, trait.holds ty) : trait.holds (packedSum types) := by
  cases trait
  · exact sum_copy types variants
  · exact sum_send types variants
  · exact sum_sync types variants

mutual
  theorem has_trait_sound {assumptions : TraitContext Γ} {trait : Trait} {ty : Ty Γ}
      (checked : HasTrait assumptions trait ty) (env : Env GF Γ)
      (available : assumptions.Satisfied env) : trait.holds (ty.interp env).ty :=
    match checked with
    | .var member => available _ _ member
    | .boolean => layout_trait _ boolLayout (fun _ _ _ => .rfl)
    | .integer => layout_trait _ intLayout (fun _ _ _ => .rfl)
    | .uninit width => by
      apply product_trait
      intro ty member
      obtain rfl := List.eq_of_mem_replicate member
      unfold packedUninitCell
      exact layout_trait _ _ (fun _ _ _ => .rfl)
    | .function _ _ _ => function_trait _ _
    | .ownedSend send => own_send _ _ (has_trait_sound send env available)
    | .ownedSync sync => own_sync _ _ (has_trait_sound sync env available)
    | .boxSend send => box_send _ (has_trait_sound send env available)
    | .boxSync sync => box_sync _ (has_trait_sound sync env available)
    | .uniqueSend send => uniq_send _ _ (has_trait_sound send env available)
    | .uniqueSync sync => uniq_sync _ _ (has_trait_sound sync env available)
    | .sharedCopy κ ty => shr_copy (env.resolveLft κ) (ty.interp env).ty
    | .sharedSend sync => shr_send _ _ (has_trait_sound sync env available)
    | .sharedSync sync => shr_sync _ _ (has_trait_sound sync env available)
    | .product fields => product_trait _ _ (have_trait_sound fields env available)
    | .sum variants => sum_trait _ _ (have_trait_sound variants env available)
  termination_by structural checked

  theorem have_trait_sound {assumptions : TraitContext Γ} {trait : Trait} {n : Nat} {types : Types Γ n}
      (checked : HaveTrait assumptions trait types) (env : Env GF Γ)
      (available : assumptions.Satisfied env) : ∀ ty ∈ (types.interp env).toList.map (·.ty), trait.holds ty :=
    match checked with
    | .nil => fun _ member => nomatch member
    | .cons (ty := ty) (rest := rest) head tail => by
      rw [Types.interp, Vector.toList_cast, Vector.toList_append]
      change ∀ t ∈ (ty.interp env).ty :: (rest.interp env).toList.map (·.ty), _
      intro t member
      rcases List.mem_cons.mp member with rfl | mem
      · exact has_trait_sound head env available
      · exact have_trait_sound tail env available t mem
  termination_by structural checked
end

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
