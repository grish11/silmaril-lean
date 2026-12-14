module

public import Silmaril.Machine.PomsetRun.While.Defs
public import Silmaril.Machine.PomsetRun.Thms
public import Silmaril.Semantics.Pomset.While.Thms

/-! # Compositional finite observations and coherent infinite prefixes -/

public section

namespace Silmaril.Machine.PomsetRun.While.Proofs

open Semantics Semantics.Pomset.While

universe u v w x y

variable {S : Type u} {A : Type v} {L : Type w} {O : Type x} {M : Model S A L O}
variable {C D : Language.{y} L} {g : Bool → Language.{y} L} {s t : S} {os : List O}

theorem finishes_seq_iff :
    Finishes M (seq C D) s os t ↔
      ∃ m xs ys, Finishes M C s xs m ∧ Finishes M D m ys t ∧ xs ++ ys = os := by
  constructor
  · rintro ⟨_, ⟨P, hp, Q, hq, rfl⟩, h⟩
    have hf : Finite P.E := by
      by_contra hn
      have hl := (accepts_iso_iff (Pomset.seqOfInfinite P Q hn)).mp h
      exact hn (Executable.finite ⟨_, _, hl⟩)
    obtain ⟨m, xs, ys, hl, hr, he⟩ :=
      accepts_concat_iff.mp ((accepts_iso_iff (Pomset.seqOfFinite P Q hf)).mp h)
    exact ⟨m, xs, ys, ⟨P, hp, hl⟩, ⟨Q, hq, hr⟩, he⟩
  · rintro ⟨m, xs, ys, ⟨P, hp, hl⟩, ⟨Q, hq, hr⟩, he⟩
    have hf := Executable.finite ⟨_, _, hl⟩
    exact ⟨_, ⟨P, hp, Q, hq, rfl⟩, (accepts_iso_iff (Pomset.seqOfFinite P Q hf)).mpr
      (accepts_concat_iff.mpr ⟨m, xs, ys, hl, hr, he⟩)⟩

/-- Split the occurrence labels, but check the machine on the entire interleaving.
Neither projected word has to execute in isolation. -/
theorem finishes_par_iff :
    Finishes M (par C D) s os t ↔
      ∃ P ∈ C, ∃ Q ∈ D, ∃ (as : List A) (tags : List (L ⊕ L)),
        as.map M.label = tags.map (Sum.elim id id) ∧
        P.IsLinearization (tags.filterMap Sum.getLeft?) ∧
        Q.IsLinearization (tags.filterMap Sum.getRight?) ∧
        M.lts.MTr s as t ∧ as.flatMap M.emit = os := by
  constructor
  · rintro ⟨_, ⟨P, hp, Q, hq, rfl⟩, as, ⟨hl, hr⟩, he⟩
    obtain ⟨tags, ht, h₁, h₂⟩ := Pomset.isLinearization_par_iff.mp hl
    exact ⟨P, hp, Q, hq, as, tags, ht, h₁, h₂, hr, he⟩
  · rintro ⟨P, hp, Q, hq, as, tags, ht, h₁, h₂, hr, he⟩
    exact ⟨_, ⟨P, hp, Q, hq, rfl⟩, as,
      ⟨Pomset.isLinearization_par_iff.mpr ⟨tags, ht, h₁, h₂⟩, hr⟩, he⟩

theorem finishes_branch_iff :
    Finishes M (branch g C D) s os t ↔
      Finishes M (seq (g true) C) s os t ∨ Finishes M (seq (g false) D) s os t := by
  constructor
  · rintro ⟨P, h | h, r⟩
    · exact .inl ⟨P, h, r⟩
    · exact .inr ⟨P, h, r⟩
  · rintro (⟨P, h, r⟩ | ⟨P, h, r⟩)
    · exact ⟨P, .inl h, r⟩
    · exact ⟨P, .inr h, r⟩

theorem finishes_loop_iff (hg : ∀ B ∈ g true, Nonempty B.E) :
    Finishes M (loop g C) s os t ↔ ∃ n, Finishes M (unroll g C n) s os t := by
  constructor
  · rintro ⟨P, h | h, r⟩
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      exact ⟨n, P, hn, r⟩
    · exact (unrollOmega_infinite hg h (Executable.finite ⟨_, _, r⟩)).elim
  · rintro ⟨n, P, hn, r⟩
    exact ⟨P, .inl (Set.mem_iUnion.mpr ⟨n, hn⟩), r⟩

/-- A single member supplies all finite prefixes of the same state path. -/
theorem RunsForever.prefixes {a : ℕ → A} {path : ℕ → S} (h : RunsForever M C a path) :
    ∃ P ∈ C, ∀ n, PrefixAccepts M P (path 0)
      ((List.ofFn (fun i : Fin n => a i.val)).flatMap M.emit) (path n) := by
  obtain ⟨P, hp, _, r⟩ := h
  exact ⟨P, hp, r.prefixAccepts⟩

end Silmaril.Machine.PomsetRun.While.Proofs
