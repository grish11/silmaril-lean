module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Expansion

/-! # Flat translation, exact typing and opcode change -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w
variable {Φ : Type u} {Ψ : Type v} {τ : Type w} {l m n b e : Nat} {p : Profile}

namespace Flat

/-- A native flat tree must have at least one jump target. This holds even without typing. -/
theorem native_labels (r : LambdaSSA.Flat Φ l n) : 0 < l :=
  Proofs.SSA.IndexedLambdaSSA.Flat.native_labels r

@[simp] theorem expand_quote (p : Profile) (target : Fin l) (r : LambdaSSA.Flat Φ l n) :
    (quote p r).expand target = r :=
  Proofs.SSA.IndexedLambdaSSA.Flat.expand_quote p target r

def presentation (p : Profile) (target : Fin l) :
    IndexedProducts.Split (Flat p Φ l n) (LambdaSSA.Flat Φ l n) :=
  ⟨expand target, quote p, expand_quote p target⟩

@[simp] theorem expandTo_mapInstr (f : Φ → Ψ) (ι : Fin l → Fin m) (target : Fin m)
    (r : Flat p Φ l n) :
    (r.mapInstr f).expandTo ι target = (r.expandTo ι target).mapInstr f :=
  Proofs.SSA.IndexedLambdaSSA.Flat.expandTo_mapInstr f ι target r

variable [TypeFormers τ] [HasTy Φ τ] {L : Fin l → τ} {β : BoundCtx τ n}

/-- Written edges must keep their payload types. The aborting edge can target any type. -/
theorem Typed.expandTo {J : Fin m → τ} {ι : Fin l → Fin m} (target : Fin m)
    (hι : ∀ i, L i = J (ι i)) {r : Flat p Φ l n} (h : r.Typed L β) :
    (r.expandTo ι target).HasType J β :=
  Proofs.SSA.IndexedLambdaSSA.Flat.typed_expandTo target hι h

theorem Typed.expand (target : Fin l) {r : Flat p Φ l n} (h : r.Typed L β) :
    (r.expand target).HasType L β :=
  h.expandTo target (fun _ => rfl)

theorem typed_quote (p : Profile) {r : LambdaSSA.Flat Φ l n} (h : r.HasType L β) :
    (quote p r).Typed L β :=
  Proofs.SSA.IndexedLambdaSSA.Flat.typed_quote p h

theorem Typed.mapInstr [HasTy Ψ τ] {f : Φ → Ψ} (hf : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {r : Flat p Φ l n} (h : r.Typed L β) : (r.mapInstr f).Typed L β :=
  Proofs.SSA.IndexedLambdaSSA.Flat.typed_mapInstr hf h

end Flat

namespace FiniteCFG

@[simp] theorem expand_quote (p : Profile) (target : Fin (b + e)) (g : LambdaSSA.FiniteCFG Φ b e n) :
    (quote p g).expand target = g := by
  simp only [expand, quote, Flat.expand_quote]

def presentation (p : Profile) (target : Fin (b + e)) :
    IndexedProducts.Split (FiniteCFG p Φ b e n) (LambdaSSA.FiniteCFG Φ b e n) :=
  ⟨expand target, quote p, expand_quote p target⟩

@[simp] theorem expand_mapInstr (f : Φ → Ψ) (target : Fin (b + e)) (g : FiniteCFG p Φ b e n) :
    (g.mapInstr f).expand target = (g.expand target).mapInstr f := by
  simp only [mapInstr, expand, Flat.expand, Flat.expandTo_mapInstr, LambdaSSA.FiniteCFG.mapInstr]

@[simp] theorem pad_mapInstr (f : Φ → Ψ) (g : FiniteCFG p Φ 0 0 n) :
    (g.mapInstr f).pad = g.pad.mapInstr f := by
  simp only [mapInstr, pad, Flat.expandTo_mapInstr, LambdaSSA.FiniteCFG.mapInstr,
    LambdaSSA.Flat.mapInstr, LetCase.LocallyNameless.Tm.mapInstr_bv]

variable [TypeFormers τ] [HasTy Φ τ] {β : BoundCtx τ n} {R : Fin b → τ} {D : Fin e → τ}

theorem Typed.expand (target : Fin (b + e)) {g : FiniteCFG p Φ b e n} (h : g.Typed β R D) :
    (g.expand target).HasType β R D :=
  ⟨h.entry.expand target, fun i => (h.block i).expand target⟩

/-- The added loop may take any payload type. The entry institution chooses unit. -/
theorem Typed.pad {g : FiniteCFG p Φ 0 0 n} {R D : Fin 0 → τ} (h : g.Typed β R D) (A : τ) :
    g.pad.HasType β (fun _ => A) D :=
  ⟨h.entry.expandTo 0 (fun i => i.elim0), fun _ => .br .bv⟩

theorem typed_quote (p : Profile) {g : LambdaSSA.FiniteCFG Φ b e n} (h : g.HasType β R D) :
    (quote p g).Typed β R D :=
  ⟨Flat.typed_quote p h.entry, fun i => Flat.typed_quote p (h.block i)⟩

theorem Typed.mapInstr [HasTy Ψ τ] {f : Φ → Ψ} (hf : LambdaSSA.InstructionMap.PreservesTypes (τ := τ) f)
    {g : FiniteCFG p Φ b e n} (h : g.Typed β R D) : (g.mapInstr f).Typed β R D :=
  ⟨h.entry.mapInstr hf, fun i => (h.block i).mapInstr hf⟩

end FiniteCFG
end Silmaril.SSA.IndexedLambdaSSA
