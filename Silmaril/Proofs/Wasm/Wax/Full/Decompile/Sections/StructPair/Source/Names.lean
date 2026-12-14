module

public import Silmaril.Wasm.Wax.Full.Decompile.Sections.StructPair.Source.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.StructPair.Source
open Silmaril.Wasm.Wax.Full.Decompile.Convert (typeName)

public theorem chars (i : Nat) : (typeName i).toList = 't' :: '_' :: Nat.toDigits 10 i := by
  simp [typeName, toString, Nat.toList_repr]

public theorem concrete (i : Nat) : Parse.absHeapType? (typeName i) = none := by
  unfold Parse.absHeapType?
  split <;> first | rfl | (rename_i h; have he := congrArg String.toList h; rw [chars] at he; cases he)

public theorem render_pair (n : Nat) :
    Render.field (.type_ (Decompile.StructPair.pair n)) = .ok (text n) := by
  have h : Nat.ofDigitChars 10 ((typeName n).toList.drop 2) 0 = n := by
    rw [chars]
    exact Nat.ofDigitChars_ten_toDigits
  simp only [Render.field, Decompile.StructPair.pair, Decompile.Convert.structPair,
    Decompile.Convert.pairMember, Render.structPair, Render.isPairMember, Decompile.Convert.ident,
    Decompile.Convert.L, Located.noLoc, h]
  simp [typeName, text, line, pure, Except.pure]

private theorem member_shape (s : SubType) (j : Nat)
    (h : Render.isPairMember (typeName j) s = true) :
    relocSubType Loc.dummy s = Decompile.StructPair.member j := by
  unfold Render.isPairMember at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [relocSubType, relocCompType, relocFieldType, relocStorageType, relocValType,
      relocRefType, relocHeapType, relocIdent, h.1, h.2,
      Decompile.StructPair.member, Decompile.Convert.pairMember, Decompile.Convert.L,
      Decompile.Convert.ident, Located.noLoc]
  · contradiction

/-- Modulo source locations the new branch accepts only the generated pair. -/
public theorem only_pair (g : RecType) (s : String) (hg : g.length ≠ 1)
    (hr : Render.field (.type_ g) = .ok s) :
    ∃ n, relocRecType Loc.dummy g = Decompile.StructPair.pair n ∧ s = text n := by
  rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · cases hr
  · exact (hg rfl).elim
  · let n := Nat.ofDigitChars 10 (a.desc.1.desc.toList.drop 2) 0
    change (if a.desc.1.desc == typeName n && b.desc.1.desc == typeName (n + 1) &&
      Render.isPairMember (typeName (n + 1)) a.desc.2 && Render.isPairMember (typeName n) b.desc.2
      then .ok (text n) else Render.unsupported "recursion groups") = .ok s at hr
    split at hr
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hx, hy⟩, hl⟩, hr'⟩ := h
      refine ⟨n, ?_, (Except.ok.inj hr).symm⟩
      simp [relocRecType, relocIdent, member_shape _ _ hl, member_shape _ _ hr', hx, hy,
        Decompile.StructPair.pair, Decompile.Convert.structPair, Decompile.Convert.ident,
        Decompile.Convert.L, Located.noLoc]
    · cases hr
  · cases hr

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Sections.StructPair.Source
