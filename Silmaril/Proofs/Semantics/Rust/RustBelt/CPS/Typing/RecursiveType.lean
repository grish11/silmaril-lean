module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.RecursiveType.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Constructors.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.OFE
open CPS.Typing.RecursiveBody

variable {GF : BundledGFunctors} [TypeG GF]

mutual
  theorem interp_width (body : RecursiveBody) (self : PackedType GF) :
      (body.interp self).size = body.width self.size := by
    cases body with
    | self | unit | integer | boolean | owned | unique | shared => rfl
    | product fields =>
      rw [interp, packed_product_size, interp_widths]
      rfl
    | sum variants =>
      change 1 + sumPayloadSize (interpList self variants) = 1 + (widths self.size variants).foldr max 0
      unfold sumPayloadSize
      rw [← List.foldr_map, interp_widths]

  private theorem interp_widths (types : List RecursiveBody) (self : PackedType GF) :
      (interpList self types).map PackedType.size = widths self.size types := by
    cases types with
    | nil => rfl
    | cons ty types =>
      simp only [interpList, List.map_cons, widths, interp_width ty self, interp_widths types self]
end

private theorem type_later_map {T : PackedType GF → PackedType GF} (ne : TypeNonExpansive T)
    {n : Nat} {a b : PackedType GF} (near : typeDist2Later n a b) :
    typeDist2Later n (T a) (T b) := by
  cases n with
  | zero => trivial
  | succ n => exact ne n near

mutual
  theorem interp_nonexpansive (body : RecursiveBody) :
      TypeNonExpansive (fun self : PackedType GF => body.interp self) := by
    intro n a b near
    cases body with
    | self => exact near
    | unit | integer | boolean => exact dist_typeDist2 .rfl
    | owned allocation ty =>
      exact type_contractive_type_ne (own_ptr_type_contractive allocation) n (interp_nonexpansive ty n near)
    | unique κ ty =>
      exact type_contractive_type_ne (uniq_ref_type_contractive κ) n (interp_nonexpansive ty n near)
    | shared κ ty =>
      exact type_contractive_type_ne (shr_type_contractive κ) n (interp_nonexpansive ty n near)
    | product fields => exact product_type_dist (interp_list_dist fields near)
    | sum variants => exact sum_type_dist (interp_list_dist variants near)

  private theorem interp_list_dist (types : List RecursiveBody) {n : Nat} {a b : PackedType GF}
      (near : typeDist2 n a b) : List.Forall₂ (typeDist2 n) (interpList a types) (interpList b types) := by
    cases types with
    | nil => exact .nil
    | cons ty types => exact .cons (interp_nonexpansive ty n near) (interp_list_dist types near)
end

theorem interp_contractive {body : RecursiveBody} (guarded : body.Guarded) :
    TypeContractive (fun self : PackedType GF => body.interp self) := by
  refine Guarded.rec (motive_1 := fun ty _ => TypeContractive (fun self : PackedType GF => ty.interp self))
    (motive_2 := fun types _ => ∀ n {a b : PackedType GF}, typeDist2Later n a b →
      List.Forall₂ (typeDist2 n) (interpList a types) (interpList b types))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ guarded
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro _ _ _ _
    exact dist_typeDist2 .rfl
  · intro n ty index a b near
    exact own_ptr_type_contractive n index (type_later_map (interp_nonexpansive ty) near)
  · intro κ ty index a b near
    exact uniq_ref_type_contractive κ index (type_later_map (interp_nonexpansive ty) near)
  · intro κ ty index a b near
    exact shr_type_contractive κ index (type_later_map (interp_nonexpansive ty) near)
  · intro _ _ fields n a b near
    exact product_type_dist (fields n near)
  · intro _ _ variants n a b near
    exact sum_type_dist (variants n near)
  · intro _ _ _ _
    exact .nil
  · intro _ _ _ _ head tail n a b near
    exact .cons (head n near) (tail n near)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.RecursiveBody
