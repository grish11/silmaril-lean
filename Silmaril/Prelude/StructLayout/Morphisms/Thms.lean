module

public import Silmaril.Prelude.StructLayout.Recovery.Thms
public import Silmaril.Prelude.Image.Category.Defs

/-! # Maps between the canonical and full interpretations of the same plan -/

@[expose] public section

namespace Silmaril.StructLayout

variable {S : Type} {m : Mode} (L : Schema S m)

abbrev canonicalBundle (d : Image.Mode) : Image.ImagesBundle Blob d := ⟨Canonical L⟩
abbrev fullBundle (d : Image.Mode) : Image.ImagesBundle Blob d := ⟨Full L⟩

/-- The representative is among the permitted full images. -/
def inclusion : (canonicalBundle L .preserve).Hom (fullBundle L .preserve) :=
  ⟨fun x => ⟨x.value⟩, fun x _ h => h ▸ L.encode_valid x.value⟩

/-- Normalization keeps the state. It reflects membership, since other
representations of the same state can disappear. -/
def normalize : (fullBundle L .reflect).Hom (canonicalBundle L .reflect) :=
  ⟨fun x => ⟨x.value⟩, fun x _ h => h ▸ L.encode_valid x.value⟩

theorem normalize_inclusion (x : Canonical L) :
    (normalize L).fn ((inclusion L).fn x) = x := rfl

theorem inclusion_normalize (x : Full L) :
    (inclusion L).fn ((normalize L).fn x) = x := rfl

/-- No bytes are lost when all fields are singletons and there are no gaps. -/
def normalizeExact (hd : ∀ s, L.UniqueFields s)
    (hp : ∀ s, (L.planFor s).padding L.tailPad = []) :
    (fullBundle L .exact).Hom (canonicalBundle L .exact) :=
  ⟨fun x => ⟨x.value⟩, fun x _ =>
    ⟨fun h => L.unique_image h (hd x.value) (hp x.value), (normalize L).respects x _⟩⟩

end Silmaril.StructLayout
