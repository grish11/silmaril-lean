module

public import Silmaril.SSA.CalculusInstitution.Presented
public import Silmaril.SSA.CalculusInstitution.ModelTransport
public import Silmaril.SSA.IndexedKrishnaswami.Validation

/-!
# Ambient equations over ordered profiles

Use the expansion and quotient syntax from IndexedKrishnaswami unchanged.
The signature and local judgment determine the types on both sides.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.IndexedAmbient

open CategoryTheory _root_.SSA _root_.SSA.Indexed Silmaril.Logic.Institution
open Silmaril.SSA.IndexedProducts (TermPresentation)

universe w v u i

variable (d : Dialect) {L : Language.{1, 0, 0} Sig}
  (Q : Action L) (P : TermPresentation L) (A : Semantics L)
  (h : ∀ S (p : Sentence L S) M, (A.room S).Sat M p ↔ A.Holds M (Q.inline p))

/-- Keep raw profiles. Both operands are classes at the expanded ambient judgment. -/
def ambient : Indexed.Signature d ⥤ Room :=
  expansion d ⋙ (Q.presented P A h).toRoomFunctor

def expansionIso :
    ambient d Q P A h ≅ expansion d ⋙ (Q.classic A h).toRoomFunctor :=
  Functor.isoWhiskerLeft (expansion d) (Q.presentedIso P A h)

theorem entails_inline {S : Indexed.Signature d} (Γ : Set (Sentence P.language (Profile.expand S)))
    (p : Sentence P.language (Profile.expand S)) :
    ((institution d P A).obj S).Entails Γ p ↔
      ((ambient d Q P A h).obj S).Entails ((Q.present P).inline '' Γ) ((Q.present P).inline p) :=
  Q.entails_presented P A h Γ p

variable {H : Type i} (b : H → World.{w, v, u})

def iter (ε : Eff) : Indexed.Signature d ⥤ Room :=
  ambient d (Inlined.iterAction ε) (expressions d ε) ((Freyd.iter ε).inFamily b)
    (fun _ => Freyd.sat_inlineIter b)

def pure : Indexed.Signature d ⥤ Room :=
  ambient d (Inlined.iterAction .pure) (expressions d .pure) (Freyd.pure.inFamily b)
    (fun _ => Freyd.sat_inlinePure b)

def lab : Indexed.Signature d ⥤ Room :=
  ambient d Inlined.labAction (controls d) (Freyd.lab.inFamily b)
    (fun _ => Freyd.sat_inlineLab b)

variable {d} {S T : Indexed.Signature d}

/-- The source program's dominance evidence is used at its original signature.
Quote the compiled label equation at the expanded target profile. -/
def compile (p : Sentence (programs d).language (Profile.expand S)) :
    Equation (controls d).language (Profile.expand S) :=
  ((controls d).equations _).symm (Freyd.inlineProgram (decode (programs d) p))

theorem expand_compile (p : Sentence (programs d).language (Profile.expand S)) :
    (controls d).equations _ (compile p) = Freyd.inlineProgram (decode (programs d) p) :=
  ((controls d).equations _).apply_symm_apply _

/-- Changing the profile before compilation or after it gives the same classes. -/
theorem compile_map (f : S ⟶ T) (p : Sentence (programs d).language (Profile.expand S)) :
    compile (S := T) (p.map ((expansion d).map f)) =
      (Inlined.labAction.present (controls d)).map ((expansion d).map f) (compile p) := by
  let g : Profile.expand S ⟶ Profile.expand T := (expansion d).map f
  exact congrArg ((controls d).equations _).symm ((SigMap.labelEquation_comp p.link g _).trans
    (congrArg (SigMap.labelEquation g) (expand_compile p).symm))

theorem sat_compile (p : Sentence (programs d).language (Profile.expand S))
    (M : ((lab d b).obj S).Mod) :
    ((lab d b).obj S).Sat M (compile p) ↔
      ((institution d (programs d) (Freyd.program.inFamily b)).obj S).Sat M p :=
  (iff_of_eq (congrArg ((Freyd.lab.inFamily b).Holds M) (expand_compile p))).trans
    (Inlined.sat_program b M (decode (programs d) p))

theorem entails_compile (Γ : Set (Sentence (programs d).language (Profile.expand S)))
    (p : Sentence (programs d).language (Profile.expand S)) :
    ((institution d (programs d) (Freyd.program.inFamily b)).obj S).Entails Γ p ↔
      ((lab d b).obj S).Entails (compile '' Γ) (compile p) := by
  refine forall_congr' fun M => imp_congr ?_ (sat_compile b p M).symm
  exact ⟨fun a _ ⟨q, hq, he⟩ => he ▸ (sat_compile b q M).mpr (a q hq),
    fun a q hq => (sat_compile b q M).mp (a _ ⟨q, hq, rfl⟩)⟩

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : H → IndexedElgotFreyd.{w} V)

def labIsos (d : Dialect) : Indexed.Signature d ⥤ Room :=
  ambient d Inlined.labAction (controls d) (Freyd.lab.withIsos K)
    (fun _ p M => Freyd.sat_inlineLab (Freyd.world K) p ⟨⟨M.bg, M.interp⟩⟩)

/-- Compilation may also change effect representation along a model isomorphism.
This includes signature change along the program equation's local link. -/
theorem sat_compile_iso {I J : Freyd.Model K (Profile.expand S)} (e : Freyd.ModelIso I J)
    (p : Sentence (programs d).language (Profile.expand S)) :
    ((labIsos K d).obj S).Sat J (compile p) ↔
      ((institution d (programs d) (Freyd.program.withIsos K)).obj S).Sat I p :=
  (sat_compile (Freyd.world K) p ⟨⟨J.bg, J.interp⟩⟩).trans
    (e.sat_program (decode (programs d) p))

/-- Lift the ambient equations to the universe of linked program sentences. -/
def liftedLab (d : Dialect) : Indexed.Signature d ⥤ Room :=
  expansion d ⋙ (Inlined.labAction.present (controls d)).institution
    ((controls d).semantics (Freyd.lab.withIsos K))
    (Inlined.labAction.sat_present (controls d) (Freyd.lab.withIsos K)
      (fun _ p M => Freyd.sat_inlineLab (Freyd.world K) p ⟨⟨M.bg, M.interp⟩⟩))

/-- The compiler is natural over raw profiles and retains all model morphisms. -/
def compileIsos (d : Dialect) :
    Inst.CoHom ⟨_, institution d (programs d) (Freyd.program.withIsos K)⟩ ⟨_, liftedLab K d⟩ where
  Φ := 𝟭 _
  ρ :=
    { app := fun S => ⟨fun p => ⟨compile (S := S) p⟩, 𝟭 _,
        fun M p => sat_compile_iso K (Freyd.ModelIso.refl M) p⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun p => congrArg ULift.up (compile_map f p)) rfl }

end Silmaril.SSA.CalculusInstitution.IndexedAmbient
