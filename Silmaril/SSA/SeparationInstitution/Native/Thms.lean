module

public import Silmaril.SSA.SeparationInstitution.Native.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.Native.Links

/-! # Institutional consequence for a family of native interpretations -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Native

open CategoryTheory Silmaril.Logic.Institution
open _root_.SSA (SepAlg)

variable {G W X K M N : Type}

theorem translate_id : translate (G := G) (W := W) (X := X) (id : N → N) = 𝟙 _ := rfl

theorem translate_comp (f : K → M) (g : M → N) :
    translate (G := G) (W := W) (X := X) (g ∘ f) = translate f ≫ translate g := rfl

theorem map_contract (f : M → N) (p : G → Set W) (t : M) (q : G → X → Set W) :
    (contract p t q).map (translate f) = contract p (f t) q :=
  congrArg (fun i => Sentence.triple (A := signature G W X N) i (.atom p) (.name (f t))
    (fun x => .atom (fun g => q g x))) (funext fun e => Empty.elim e)

theorem post_fiber (Q : Set (X × W)) : post (fiber Q) = Q := rfl

theorem fiber_post (q : X → Set W) : fiber (post q) = q := rfl

variable [SepAlg W] (J : Meaning G W X N)

theorem sep_star (p q : Set W) : (resource W).sep p q = SepAlg.star p q :=
  Proofs.SSA.SeparationInstitution.Native.sep_star p q

theorem linked_satisfaction {A B : Link G W X N} (f : A ⟶ B) (g : Discrete G)
    (s : Sentence A.left) : (room J B).Sat g (s.map f.left) ↔ (room J A).Sat g s :=
  Proofs.SSA.SeparationInstitution.Native.linked_satisfaction J f g s

/-- A link fixes the code and predicate interpretations. Reducts retain
the input, since commuting triangles give the same interpretation there. -/
def institution : Link G W X N ⥤ Room where
  obj := room J
  map f := ⟨Sentence.map f.left, 𝟭 _, linked_satisfaction J f⟩
  map_id _ := Room.hom_ext (funext Sentence.map_id) rfl
  map_comp f g := Room.hom_ext (funext (Sentence.map_comp f.left g.left)) rfl

def inst : Inst := ⟨Link G W X N, institution J⟩

/-- Every link map preserves and reflects consequence, including premises.
This statement is relative to the chosen family of interpretations. -/
theorem entails_iff {A B : Link G W X N} (f : A ⟶ B)
    (H : Set (Sentence A.left)) (s : Sentence A.left) :
    (room J A).Entails H s ↔ (room J B).Entails (Sentence.map f.left '' H) (s.map f.left) :=
  ((institution J).map f).entails_map_iff (fun g => ⟨g, rfl⟩) H s

/-- Link a different code language to the same native semantics. -/
def codeLink (f : M → N) : Link G W X N := Over.mk (translate f)

def toNative (f : M → N) : codeLink (G := G) (W := W) (X := X) f ⟶ native G W X N :=
  Over.homMk (translate f) (Category.comp_id _)

/-- A compositional compiler stage is itself a map of linked signatures. -/
def stage (f : K → M) (g : M → N) :
    codeLink (G := G) (W := W) (X := X) (g ∘ f) ⟶ codeLink g :=
  Over.homMk (translate f) (translate_comp f g).symm

theorem implemented_iff (f : M → N) (p : G → Set W) (t : M) (q : G → X → Set W) :
    (room J (codeLink f)).Entails ∅ (contract p t q) ↔ Valid J (contract p (f t) q) := by
  exact ⟨fun h g _ => h g (fun _ e => e.elim), fun h g _ => h g (fun _ e => e.elim)⟩

theorem valid_iff (s : Sentence (signature G W X N)) :
    Valid J s ↔ ∀ g, s.Satisfies (model J g) :=
  ⟨fun h g => h ⟨g⟩ (fun _ e => e.elim), fun h g _ => h g.as⟩

theorem contract_iff (p : G → Set W) (t : N) (q : G → X → Set W) :
    Valid J (contract p t q) ↔ ∀ g, J g t (p g) (q g) :=
  valid_iff J _

theorem framed_iff (p : G → Set W) (t : N) (q : G → X → Set W) (f : G → Set W) :
    Valid J (framed p t q f) ↔
      ∀ g, J g t (SepAlg.star (p g) (f g)) (fun x => SepAlg.star (q g x) (f g)) := by
  rw [valid_iff]
  simp only [← sep_star]
  rfl

end Silmaril.SSA.SeparationInstitution.Native
