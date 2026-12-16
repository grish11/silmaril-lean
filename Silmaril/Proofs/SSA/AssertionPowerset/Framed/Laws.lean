module

public import Silmaril.SSA.AssertionPowerset.Framed.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open Silmaril.Relational.UB
open SSA.SepAlg

universe u
variable {H X Y : Type u} [SSA.SepAlg H]
    {S S' : Set H} {c d : Beh H X} {Q Q' : Post H X} {R : Post H Y}
    {k l : X → Beh H Y}

theorem star_wand (P F R : Set H) : star P F ⊆ R ↔ P ⊆ wand F R := by
  constructor
  · exact fun h _ hp _ hf _ j => h ⟨_, _, hp, hf, j⟩
  · rintro h w ⟨p, f, hp, hf, j⟩
    exact h hp f hf w j

theorem agree_iff (S : Set H) (c d : Beh H X) :
    Agree S c d ↔ ∀ w ∈ star S Set.univ, c w = d w := by
  constructor
  · rintro e w ⟨a, g, ha, _, j⟩
    exact e a ha g w j
  · exact fun e a ha g w j => e w ⟨a, g, ha, trivial, j⟩

theorem triple_mono (hc : Triple S c Q) (hp : S' ⊆ S) (hq : ∀ x, Q x ⊆ Q' x) :
    Triple S' c Q' := by
  intro h hh g w j
  exact Catastrophic.wp_mono (fun p ⟨a, ha, ja⟩ => ⟨a, hq p.1 ha, ja⟩) (hc (hp hh) g w j)

theorem triple_ret (Q : Post H X) (x : X) : Triple (Q x) (ret x) Q := by
  intro h hx g w hw
  exact (Catastrophic.wp_pure _).mpr ⟨h, hx, hw⟩

theorem triple_seq (hc : Triple S c Q) (hk : ∀ x, Triple (Q x) (k x) R) :
    Triple S (seq c k) R := by
  intro h hh g w j
  apply (Catastrophic.wp_bind ..).mpr
  refine Catastrophic.wp_mono ?_ (hc hh g w j)
  rintro ⟨x, v⟩ ⟨a, ha, ja⟩
  exact hk x ha g v ja

theorem agree_seq (hc : Triple S c Q) (eq : Agree S c d)
    (next : ∀ x, Agree (Q x) (k x) (l x)) : Agree S (seq c k) (seq d l) := by
  intro h hh g w j
  obtain ⟨safe, out⟩ := (Catastrophic.wp_iff _).mp (hc hh g w j)
  unfold seq
  rw [← eq h hh g w j, ← Catastrophic.defined_forget safe]
  apply Catastrophic.bind_congr
  rintro ⟨x, v⟩ mem
  obtain ⟨a, ha, ja⟩ := out (x, v) mem
  exact next x a ha g v ja

theorem triple_frame (hc : Triple S c Q) (F : Set H) :
    Triple (star S F) c (fun x => star (Q x) F) := by
  rintro h ⟨a, f, ha, hf, jaf⟩ g w jhg
  obtain ⟨fg, jfg, j⟩ := join_assoc jaf jhg
  refine Catastrophic.wp_mono ?_ (hc ha fg w j)
  rintro p ⟨a', ha', j'⟩
  obtain ⟨h', ja'f, jh'g⟩ := join_assoc' j' jfg
  exact ⟨h', ⟨a', f, ha', hf, ja'f⟩, jh'g⟩

theorem agree_frame (eq : Agree S c d) (F : Set H) : Agree (star S F) c d := by
  rintro h ⟨a, f, ha, _, jaf⟩ g w jhg
  obtain ⟨fg, _, j⟩ := join_assoc jaf jhg
  exact eq a ha fg w j

theorem equal_frame (eq : Equal S c d Q) (F : Set H) :
    Equal (star S F) c d (fun x => star (Q x) F) :=
  ⟨triple_frame eq.1 F, triple_frame eq.2.1 F, agree_frame eq.2.2 F⟩

theorem equal_seq (eq : Equal S c d Q) (next : ∀ x, Equal (Q x) (k x) (l x) R) :
    Equal S (seq c k) (seq d l) R :=
  ⟨triple_seq eq.1 fun x => (next x).1, triple_seq eq.2.1 fun x => (next x).2.1,
    agree_seq eq.1 eq.2.2 fun x => (next x).2.2⟩

theorem triple_iUnion {I : Type*} (P : I → Set H) :
    Triple (⋃ i, P i) c Q ↔ ∀ i, Triple (P i) c Q :=
  Set.iUnion_subset_iff

theorem equal_iUnion {I : Type*} (P : I → Set H) :
    Equal (⋃ i, P i) c d Q ↔ ∀ i, Equal (P i) c d Q := by
  unfold Equal
  rw [triple_iUnion, triple_iUnion]
  constructor
  · rintro ⟨hc, hd, ha⟩ i
    exact ⟨hc i, hd i, fun h hh => ha h (Set.mem_iUnion_of_mem i hh)⟩
  · intro h
    refine ⟨fun i => (h i).1, fun i => (h i).2.1, fun a ha => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact (h i).2.2 a hi

private theorem point_test (a : Catastrophic X) (ha : a ≠ ⊤) (x : X) :
    Catastrophic.wp (· ≠ x) a ↔ x ∉ a.forget := by
  rw [Catastrophic.wp_iff]
  exact ⟨fun h hx => h.2 x hx rfl, fun h => ⟨ha, fun _ hy eq => h (eq ▸ hy)⟩⟩

theorem equal_iff_tests :
    Equal S c d Q ↔ Triple S c Q ∧ Triple S d Q ∧
      ∀ w ∈ star S Set.univ, ∀ p : X × H,
        Catastrophic.wp (· ≠ p) (c w) ↔ Catastrophic.wp (· ≠ p) (d w) := by
  constructor
  · rintro ⟨hc, hd, eq⟩
    exact ⟨hc, hd, fun w hw p => by rw [(agree_iff ..).mp eq w hw]⟩
  · rintro ⟨hc, hd, test⟩
    refine ⟨hc, hd, fun h hh g w j => ?_⟩
    have cSafe := ((Catastrophic.wp_iff _).mp (hc hh g w j)).1
    have dSafe := ((Catastrophic.wp_iff _).mp (hd hh g w j)).1
    have same : (c w).forget = (d w).forget := by
      ext p
      have test' := test w ⟨h, g, hh, trivial, j⟩ p
      rw [point_test _ cSafe, point_test _ dSafe] at test'
      exact not_iff_not.mp test'
    rw [← Catastrophic.defined_forget cSafe, ← Catastrophic.defined_forget dSafe, same]

end Silmaril.SSA.AssertionPowerset.Proofs
