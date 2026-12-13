module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.ImportSchedule.Resolve

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.ImportSchedule

private theorem bind_eq {α β : Type} {x y : Except String α}
    {f g : α → Except String β} (h : x = y) (k : ∀ a, f a = g a) :
    (x >>= f) = (y >>= g) := by rw [h, funext k]

private theorem groups_layout (fs : List (Located (ModuleField Loc))) :
    ((fs.flatMap sourceDeclarations).filterMap fun f =>
      match f.desc with | .type_ r => some r | _ => none) =
      fs.filterMap fun f => match f.desc with | .type_ r => some r | _ => none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    rcases f with ⟨f, loc⟩
    cases f <;> simp [sourceDeclarations, List.filterMap_map]

theorem collectEnv_layout (fs : List (Located (ModuleField Loc))) :
    Lower.collectEnv (sourceLayout fs) = Lower.collectEnv fs := by
  simp only [Lower.collectEnv, sourceLayout]
  apply bind_eq
  · apply forIn_expand
    rintro ⟨f, loc⟩ tail acc
    cases f <;> simp only [sourceDeclarations, List.singleton_append]
    case import_ => simp only [List.forIn_cons, pure_bind]
    case importGroup ds => induction ds <;> simp_all
  intro a
  apply bind_eq
  · apply forIn_expand
    rintro ⟨f, loc⟩ tail acc
    cases f <;> simp only [sourceDeclarations, List.singleton_append]
    case import_ => simp only [List.forIn_cons]
    case importGroup ds =>
      induction ds generalizing acc with
      | nil => simp
      | cons d ds ih =>
        rw [List.map_cons, List.cons_append, List.forIn_cons]
        simp only [ih]
        simp only [List.forIn_cons, List.map_cons, List.forIn_nil, pure_bind, bind_assoc]
        cases d.desc.kind <;> simp only [bind_assoc, pure_bind]
        case func typ sign exact_ => cases typ <;> simp
  intro b
  erw [groups_layout fs]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule
