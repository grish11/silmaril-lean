module

public import Silmaril.SSA.SeparationInstitution.Concurrent.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-!
# Separation contracts across Neel Krishnaswami's region translations

The terms that name programs are the upstream inductive types themselves.
Translation uses the native embedding, lexical translation and extraction
from a dominance derivation. There is no restriction to acyclic code.
-/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.Concurrent

open CategoryTheory _root_.SSA _root_.SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} (T : ThrModel I) {Γ K : Ctx S} {l k : S.LTy}

/-- An input is an environment for a region, and includes an argument
for a label. -/
abbrev Input (I : Ref.Model 𝔸 S W) (Γ : Ctx S) : S.CTy → Type
  | .reg => I.env Γ
  | .lab j => I.env Γ × I.lab j

abbrev Link (Γ : Ctx S) (l : S.LTy) (j : S.CTy) :=
  Native.Link (Input I Γ j) (Owned T) (I.lab l) (CTm T Γ l j)

/-- Both forms of λ_lab judgment, at every source context and label type. -/
def lab (Γ : Ctx S) (l : S.LTy) (j : S.CTy) : Link T Γ l j :=
  Native.codeLink (fun t : LTm S Γ l j => t.emb T)

def lexical (Γ K : Ctx S) : Link T Γ (lty K) .reg :=
  Native.codeLink (fun r : Rgn S Γ K => r.tr.emb T)

def strict (Γ K : Ctx S) : Link T Γ (lty K) .reg :=
  Native.codeLink (fun r : Ord.SRgn S Γ K => r.rgn.tr.emb T)

def lexicalToLab : lexical T Γ K ⟶ lab T Γ (lty K) .reg :=
  Native.stage Rgn.tr (fun r => r.emb T)

def strictToLexical : strict T Γ K ⟶ lexical T Γ K :=
  Native.stage Ord.SRgn.rgn (fun r => r.tr.emb T)

section Ordinary

variable {P : Ord.Iface S Γ K} {keep : Ord.Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}
  (d : P.Der keep par Γ P.inpName K P.exitName none)

/-- Ordinary SSA blocks require a nesting derivation at the entry node. -/
def ordinary : Link T Γ (lty K) .reg :=
  Native.codeLink (fun g : Ord.Prog P => (d.sreg g).rgn.tr.emb T)

def ordinaryToStrict : ordinary T d ⟶ strict T Γ K :=
  Native.stage (fun g => d.sreg g) (fun r => r.rgn.tr.emb T)

/-- The route through strict syntax and the direct nesting algorithm
give the same signature map, hence the same contracts, even with effects. -/
theorem ordinary_hom :
    (ordinary T d).hom = Native.translate (fun g : Ord.Prog P => (d.reg g).tr.emb T) := by
  exact congrArg Native.translate (funext fun g =>
    congrArg (fun r : Rgn S Γ K => r.tr.emb T) (d.rgn_sreg g))

end Ordinary

variable {T}

theorem lab_region_iff (m : Mode) (L : LTyR T.parts Γ l) (r : Reg S Γ l) (P : CAssn T Γ) :
    (Native.room (regions (.safety m)) (lab T Γ l .reg)).Entails ∅
      (Native.contract P.sat r L.at) ↔ Region m L (r.emb T) P :=
  Native.implemented_iff _ _ _ _ _

theorem lab_label_iff (m : Mode) (L : LTyR T.parts Γ l) (t : Lbl S Γ l k) (B : LTyR T.parts Γ k) :
    (Native.room (labels (.safety m)) (lab T Γ l (.lab k))).Entails ∅
      (Native.contract (fun g => B.at g.1 g.2) t (fun g => L.at g.1)) ↔ Label m L (t.emb T) B :=
  Native.implemented_iff _ _ _ _ _

theorem lexical_iff (m : Mode) (L : LTyR T.parts Γ (lty K)) (r : Rgn S Γ K) (P : CAssn T Γ) :
    (Native.room (regions (.safety m)) (lexical T Γ K)).Entails ∅
      (Native.contract P.sat r L.at) ↔ Region m L (r.tr.emb T) P :=
  Native.implemented_iff _ _ _ _ _

theorem ordinary_iff {B : Ord.Iface S Γ K} {keep : Ord.Lab B.N → Prop}
    {par : B.KLab keep → Option (B.KLab keep)}
    (d : B.Der keep par Γ B.inpName K B.exitName none) (g : Ord.Prog B)
    (m : Mode) (L : LTyR T.parts Γ (lty K)) (P : CAssn T Γ) :
    (Native.room (regions (.safety m)) (ordinary T d)).Entails ∅
      (Native.contract P.sat g L.at) ↔ Region m L ((d.reg g).tr.emb T) P := by
  rw [← d.rgn_sreg g]
  exact Native.implemented_iff _ _ _ _ _

end Silmaril.SSA.SeparationInstitution.Concurrent
