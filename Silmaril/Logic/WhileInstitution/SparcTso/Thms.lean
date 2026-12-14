module

public import Silmaril.Logic.WhileInstitution.SparcTso.Defs
public import Silmaril.Logic.WhileInstitution.Programs.Thms
import Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Buffered
import Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Restriction

/-! # Transport and exact buffered comparisons for unfenced SPARC TSO -/

public section

namespace Silmaril.Logic.WhileInstitution.SparcTso

open CategoryTheory Semantics.While.SparcTso
open Semantics.SparcTso (Cmd SetSim CmdEquiv)
open Institution.Observational (Sentence)

universe u v i w o
variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Type i) (V : Type w) (O : Type o)

/-- The two program functors agree up to a bijection at each signature. -/
theorem encode_bijective (S : Sign) : Function.Bijective ((encode I V).app S) :=
  cmdEquiv.bijective

/-- Reflection of consequence over all observation assignments. -/
theorem par_faithful : (parComorphism I V O).Faithful :=
  faithful_of_injective O I _ (fun S => (encode_bijective I V S).1)

theorem seq_faithful : (seqComorphism I V O).Faithful :=
  faithful_of_injective O I _ (fun _ => seqToCmd_injective)

variable (S : Sign) (M : Model (commands V) O (I.obj S))

theorem par_mod : (parComorphism I V O).mod S M = M ∘ toCmd := rfl

theorem seq_mod : (seqComorphism I V O).mod S M = M ∘ seqToCmd := rfl

/-- Model restriction to sequential trees commutes with the backend translation. -/
theorem seq_restrict :
    (seqComorphism I V O).mod S M =
      (includeSeqComorphism _ _ O).mod S ((parComorphism I V O).mod S M) := rfl

theorem par_satisfaction (φ : Sentence ((parallel I V).obj S)) :
    ((inst (commands V) O).I.obj (I.obj S)).Sat M ((parComorphism I V O).sen S φ) ↔
      Sentence.Holds (M ∘ toCmd) φ :=
  holds_map toCmd M φ

theorem seq_satisfaction (φ : Sentence ((sequential I V).obj S)) :
    ((inst (commands V) O).I.obj (I.obj S)).Sat M ((seqComorphism I V O).sen S φ) ↔
      Sentence.Holds (M ∘ seqToCmd) φ :=
  holds_map seqToCmd M φ

/-- Every SPARC observation assignment is uniquely determined by its
restriction to parallel WHILE, at any chosen signature. -/
theorem par_mod_bijective : Function.Bijective ((parComorphism I V O).mod S) :=
  (Equiv.arrowCongr cmdEquiv.symm (Equiv.refl (Set O))).bijective

/-- With an available observation, two models differing only at `skip ∥ skip`
have the same sequential restriction. -/
theorem seq_mod_not_injective [Nonempty O] : ¬ Function.Injective ((seqComorphism I V O).mod S) :=
  Proofs.Logic.WhileInstitution.SparcTso.seq_restriction_not_injective (I.obj S) V O

section Inverse

variable (ι : Type i)

theorem fromSparc_faithful : (fromSparcComorphism.{i} V O).Faithful :=
  faithful_of_injective O (𝟭 (Type i)) _ (fun _ => cmdEquiv.symm.injective)

theorem fromSparc_sen (φ : Sentence (Cmd ι V)) :
    (fromSparcComorphism V O).sen ι φ = φ.map fromCmd := rfl

theorem fromSparc_mod (N : Model (parallel (𝟭 (Type i)) V) O ι) :
    (fromSparcComorphism V O).mod ι N = N ∘ fromCmd := rfl

@[simp] theorem par_fromSparc_sen (φ : Sentence (Cmd ι V)) :
    (parComorphism (𝟭 (Type i)) V O).sen ι ((fromSparcComorphism V O).sen ι φ) = φ := by
  change (φ.map fromCmd).map toCmd = φ
  cases φ <;> simp only [Sentence.map, to_fromCmd]

@[simp] theorem fromSparc_par_sen (φ : Sentence (Semantics.While.PProgram ι V Empty)) :
    (fromSparcComorphism V O).sen ι ((parComorphism (𝟭 (Type i)) V O).sen ι φ) = φ := by
  change (φ.map toCmd).map fromCmd = φ
  cases φ <;> simp only [Sentence.map, from_toCmd]

theorem fromSparc_sen_injective : Function.Injective ((fromSparcComorphism V O).sen ι) :=
  Function.LeftInverse.injective (par_fromSparc_sen V O ι)

@[simp] theorem fromSparc_par_mod (N : Model (commands V) O ι) :
    (fromSparcComorphism V O).mod ι ((parComorphism (𝟭 (Type i)) V O).mod ι N) = N :=
  funext fun c => congrArg N (to_fromCmd c)

@[simp] theorem par_fromSparc_mod (N : Model (parallel (𝟭 (Type i)) V) O ι) :
    (parComorphism (𝟭 (Type i)) V O).mod ι ((fromSparcComorphism V O).mod ι N) = N :=
  funext fun p => congrArg N (from_toCmd p)

/-- A SPARC comparison has the same truth value after translation when
parallel WHILE uses the restriction of the given SPARC model. -/
theorem fromSparc_satisfaction (N : Model (commands V) O ι) (φ : Sentence (Cmd ι V)) :
    ((inst (parallel (𝟭 (Type i)) V) O).I.obj ι).Sat
      ((parComorphism (𝟭 (Type i)) V O).mod ι N) ((fromSparcComorphism V O).sen ι φ) ↔
        Sentence.Holds N φ :=
  holds_map_of_agreement fromCmd N (N ∘ toCmd) (fun c => congrArg N (to_fromCmd c)) φ

end Inverse

variable {V} {Loc : Type i} [DecidableEq Loc]

/-- The model reduct changes the binding, leaving the physical observations fixed. -/
theorem bound_reduct {ι κ : Type i} (f : ι ⟶ κ) (b : κ → Loc) :
    (plain (commands V) (Observation Loc V)).reduct f (bound b) = bound (b ∘ f) :=
  funext fun c => congrArg buffered ((commands V).map_comp_apply f (↾b) c).symm

theorem bound_id : bound (V := V) (id : Loc → Loc) = buffered :=
  funext fun c => congrArg buffered ((commands V).map_id_apply Loc c)

/-- Translate the source first or precompose the physical binding. This equality
compares sets over the same physical locations, even if some names alias. -/
theorem par_observe_map {T : Sign} (f : S ⟶ T) (b : I.obj T → Loc)
    (p : Semantics.While.PProgram (I.obj S) V Empty) :
    bound b (toCmd ((parallel I V).map f p)) = bound (b ∘ I.map f) (toCmd p) :=
  (congrArg (bound b) (toCmd_map (I.map f) p)).trans
    (congrFun (bound_reduct (I.map f) b) (toCmd p))

theorem seq_observe_map {T : Sign} (f : S ⟶ T) (b : I.obj T → Loc)
    (p : Semantics.While.Program (I.obj S) V Empty) :
    bound b (seqToCmd ((sequential I V).map f p)) = bound (b ∘ I.map f) (seqToCmd p) :=
  (congrArg (bound b) (seqToCmd_map (I.map f) p)).trans
    (congrFun (bound_reduct (I.map f) b) (seqToCmd p))

/-- Same input buffer, isomorphic pomset, identical output buffer. -/
theorem buffered_le_iff (c d : Cmd Loc V) :
    Sentence.Holds buffered (.le c d) ↔ ∀ L, SetSim (c.pt L) (d.pt L) :=
  Proofs.Logic.WhileInstitution.SparcTso.buffered_subset_iff c d

theorem buffered_eq_iff (c d : Cmd Loc V) :
    Sentence.Holds buffered (.eq c d) ↔ CmdEquiv c d := by
  rw [eq_iff_mutual_le, buffered_le_iff, buffered_le_iff]
  exact ⟨fun h L => ⟨h.1 L, h.2 L⟩, fun h => ⟨fun L => (h L).1, fun L => (h L).2⟩⟩

variable (b : I.obj S → Loc)

/-- Refinement requires a match for every outcome of the left-hand program. -/
theorem par_buffered_le_iff (p q : Semantics.While.PProgram (I.obj S) V Empty) :
    ((inst (parallel I V) (Observation Loc V)).I.obj S).Sat
      ((parComorphism I V _).mod S (bound b)) (.le p q) ↔
        ∀ L, SetSim (((toCmd p).rename b).pt L) (((toCmd q).rename b).pt L) :=
  buffered_le_iff _ _

theorem seq_buffered_le_iff (p q : Semantics.While.Program (I.obj S) V Empty) :
    ((inst (sequential I V) (Observation Loc V)).I.obj S).Sat
      ((seqComorphism I V _).mod S (bound b)) (.le p q) ↔
        ∀ L, SetSim (((seqToCmd p).rename b).pt L) (((seqToCmd q).rename b).pt L) :=
  buffered_le_iff _ _

/-- Equality in the restricted parallel model is precisely backend equivalence
after binding both commands. -/
theorem par_buffered_eq_iff (p q : Semantics.While.PProgram (I.obj S) V Empty) :
    ((inst (parallel I V) (Observation Loc V)).I.obj S).Sat
      ((parComorphism I V _).mod S (bound b)) (.eq p q) ↔
        CmdEquiv ((toCmd p).rename b) ((toCmd q).rename b) :=
  buffered_eq_iff _ _

theorem seq_buffered_eq_iff (p q : Semantics.While.Program (I.obj S) V Empty) :
    ((inst (sequential I V) (Observation Loc V)).I.obj S).Sat
      ((seqComorphism I V _).mod S (bound b)) (.eq p q) ↔
        CmdEquiv ((seqToCmd p).rename b) ((seqToCmd q).rename b) :=
  buffered_eq_iff _ _

/-- For a specified family of backend tests, compare the results in each
test separately. This makes no congruence assumption on those tests. -/
theorem contextual_buffered_eq_iff {C : Type*} (test : C → Cmd Loc V → Cmd Loc V)
    (c d : Cmd Loc V) :
    Sentence.Holds (contextual fun k p => buffered (test k p)) (.eq c d) ↔
      ∀ k, CmdEquiv (test k c) (test k d) :=
  (contextual_eq_iff _ c d).trans (forall_congr' fun k => buffered_eq_iff (test k c) (test k d))

end Silmaril.Logic.WhileInstitution.SparcTso
