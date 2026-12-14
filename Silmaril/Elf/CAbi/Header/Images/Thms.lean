module

public import Silmaril.Elf.CAbi.Header.Images.Defs
public import Silmaril.Prelude.Framing.Thms
import Silmaril.Proofs.Elf.CAbi.Header.Images.Prefix

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

universe u

section
variable {H : Type u} [Image Shaped H] [Blob.Image H] [Canon Shaped H]

theorem Shaped.elf32_get32 (r : Shaped) (hw : Width .elf32 r) : .elf32 (r.get32 hw) = r := by
  cases r <;> cases hw; rfl

theorem Shaped.elf64_fields (r : Shaped) (hw : Width .elf64 r) : .elf64 r.fields = r := by
  cases r <;> cases hw; rfl

theorem project32_eq [Specific32 H] (h : H) : Shaped.elf32 (project32 h) = project h :=
  Shaped.elf32_get32 _ _

theorem project64_eq [Specific64 H] (h : H) : Shaped.elf64 (project64 h) = project h :=
  Shaped.elf64_fields _ (SpecificIn.satisfies (P := Width .elf64) h)

/-- Even if the carrier supplies its own byte provider, the entire buffer agrees. -/
theorem bytes_eq [Specific H] [Blob.Bytes H] (h : H) : Blob.bytes h = (project h).bytes :=
  (Blob.valEq_iff_bytes_eq h (project h)).mp
    (valEq_iff_canon_eq.mpr (Silmaril.Header.Specific.toBlob_eq h))

end

/-- The dynamic and constant measures agree with the projected layout. -/
theorem View.byteLength_eq {P : Shaped → Prop} [Blob.DynSized (View P)] (h : View P) :
    Blob.byteLength h = h.raw.layout.size :=
  (Blob.DynSized.size_eq (Blob.Bytes.spec h).mem).symm.trans
    ((Blob.length_ofBytes _).trans (Shaped.encode_length h.raw))

theorem validPrefix_iff {P : Shaped → Prop} {T : Type u} [Blob.Image T] [BlobLike T]
    {f : T} {n : Nat} :
    Blob.ValidPrefix (View P) f n ↔
      ∃ r : Shaped, P r ∧ r.layout.size = n ∧ r.Prefix (Blob.toBlob f) :=
  Proofs.Elf.CAbi.Header.Images.validPrefix_iff

theorem probe?_size_of_validPrefix {T : Type u} [Blob.Image T] [BlobLike T] {f : T} {n : Nat}
    (hp : Blob.ValidPrefix ValidHeader f n) :
    ∃ fmt, probe? (Blob.toBlob f).out = some fmt ∧ fmt.size = n := by
  obtain ⟨r, hv, len, pref⟩ := validPrefix_iff.mp hp
  obtain ⟨fmt, e, layout, _, _⟩ := probe?_of_valid_prefix pref hv
  exact ⟨fmt, e, (congrArg Layout.size layout).trans len⟩

instance : Blob.PrefixFree ValidHeader where
  eq_length x y :=
    let ⟨_, va, ea, pa⟩ := validPrefix_iff.mp x
    let ⟨_, vb, eb, pb⟩ := validPrefix_iff.mp y
    ea.symm.trans ((congrArg (·.layout.size) (Shaped.valid_unique pa pb va vb)).trans eb)

instance {f : Blob} : Subsingleton (FileHeader f) where
  allEq a b := by
    have e := Shaped.valid_unique a.property.2 b.property.2 a.property.1 b.property.1
    cases a; cases b; cases e; rfl

end Silmaril.Elf.CAbi.Header
