module

public import Silmaril.SSA.CalculusInstitution.Lexical
public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms
public import Silmaril.SSA.Krishnaswami.Ord.R3.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms

/-! # Ordinary SSA, strict and administrative normal forms -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe w v u i

/-- The two sides of an ordinary SSA equation may have different internal
interfaces. They share inputs and exits. Each side supplies its own checked
dominance derivation on the indicated blocks. -/
structure Program (S : Sig) (Γ L : Ctx S) where
  iface : Ord.Iface S Γ L
  prog : Ord.Prog iface
  keep : Ord.Lab iface.N → Prop
  parent : iface.KLab keep → Option (iface.KLab keep)
  rooted : Ord.Flow.Rooted parent
  der : iface.Der keep parent Γ iface.inpName L iface.exitName none

abbrev ordinary : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Program S j.1 j.2

abbrev strict : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Ord.SRgn S j.1 j.2

abbrev anf : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Ord.ARgn S j.1 j.2

def programToRegion : Lowering ordinary regions := ⟨id, fun p => p.der.reg p.prog⟩
def strictToRegion : Lowering strict regions := ⟨id, fun r => r.rgn⟩
def anfToRegion : Lowering anf regions := ⟨id, fun r => r.rgn⟩

namespace Freyd

def program : Fragment.{w, v, u, w} ordinary := programToRegion.inherited lexical
def strictRegion : Fragment.{w, v, u, w} strict := strictToRegion.inherited lexical
def anfRegion : Fragment.{w, v, u, w} anf := anfToRegion.inherited lexical

variable {H : Type i} (b : H → World.{w, v, u})

/-- Converting arbitrary lexical regions to strict SSA reflects equations too. -/
def normalize : Inst.CoHom (lexical.inFamily b).inst (strictRegion.inFamily b).inst :=
  Semantics.comorphism _ _ (fun _ e => ⟨e.judgment, e.lhs.strict, e.rhs.strict⟩) (𝟙 _)
    (fun _ M e => iff_of_eq (congrArg₂ Eq (M.as.2.sound_lab e.lhs.strict_eqv)
      (M.as.2.sound_lab e.rhs.strict_eqv)))

/-- Krishnaswami's R3 in any target signature. No reachability of deleted
blocks is required. The selected blocks and the program are the same. -/
theorem dominance {S T : Sig} (f : S ⟶ T) {Γ L : Ctx S} {P : Ord.Iface S Γ L}
    (G : Ord.Prog P) {keep : Ord.Lab P.N → Prop}
    {D D' : P.KLab keep → Option (P.KLab keep)}
    (reach : ∀ n, (P.flowOn keep).Reach (some n))
    (h : Ord.Flow.Rooted D) (h' : Ord.Flow.Rooted D')
    (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none)
    (M : ((program.inFamily b).room T).Mod) :
    ((program.inFamily b).room T).Sat M
      ⟨S, f, ⟨(Γ, L), ⟨P, G, keep, D, h, d⟩, ⟨P, G, keep, D', h', d'⟩⟩⟩ :=
  (restrict f M.as.2).sound_lab (Ord.Iface.Der.reg_eqv reach h h' d d')

end Freyd

end Silmaril.SSA.CalculusInstitution
