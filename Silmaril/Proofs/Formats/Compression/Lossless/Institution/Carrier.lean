module

public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Institution.Carrier

open CategoryTheory
open Silmaril.Formats.Compression.Lossless.Analysis
open Silmaril.Formats.Compression.Lossless.CarrierInst

theorem psat_map_iff {A B : MSig} (f : A ⟶ B) (M : PModel B) (φ : Sen A) :
    PSat M (Sen.map f φ) ↔ PSat (M.reduct f) φ := by
  unfold PSat Sen.map PModel.reduct
  rw [below_map_iff]
  have : (fun x => B.size (f.map x)) = A.size := funext f.preserves
  rw [this]
  rfl

theorem Sen.map_id {A : MSig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := by
  obtain ⟨P, p, q⟩ := φ
  change (List.map (fun x : A.Carrier × Nat => (x.1, x.2)) P, p, q) = (P, p, q)
  simp

theorem Sen.map_comp {A B C : MSig} (f : A ⟶ B) (g : B ⟶ C) (φ : Sen A) :
    Sen.map (f ≫ g) φ = Sen.map g (Sen.map f φ) := by
  obtain ⟨P, p, q⟩ := φ
  simp [Sen.map, Law.map, List.map_map]
  intros
  rfl

end Silmaril.Proofs.Formats.Compression.Lossless.Institution.Carrier
