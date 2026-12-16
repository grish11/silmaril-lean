module

public import Silmaril.SSA.RuleCorrespondence.Heap
public import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.RuleCorrespondence.Derived

/-!
# Using the base heap equations

New derivations for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md`
§1.9. See `NOTICES/KrishnaswamiSSA`. Store elimination needs an
equation for the continuation under **all** contents and the same frame.
-/

public section

namespace SSA.RuleCorrespondence

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k}
  {r s : RTm (model 𝔸) Γ k .reg} {P F : Assn (model 𝔸) Γ}

/-- The unframed instance of the actual substitution-and-frame axiom rule. -/
theorem apply_rule (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) :=
  Proofs.apply_rule h hr hs

/-- Syntactic endpoint typings discharge the two semantic typing requirements. -/
theorem derive {m n : Mode} {a b : E.E Γ} (h : HeapRule P r s)
    (hr : Der (baseSpecs 𝔸) E (.reg m L r P a))
    (hs : Der (baseSpecs 𝔸) E (.reg n L s P b)) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) :=
  Proofs.derive h hr hs

variable {l : Tm sig .pure Γ (.base .loc)} (v : Tm sig .pure Γ (.base .val))

/-- Eliminate a dead store at an arbitrary typed stoup. Substitution laws
are used only to weaken the hypothesis by a name-free unit variable. -/
theorem dead_store (eff : BaseStructure.EffectSubst E)
    (h : Der (baseSpecs 𝔸) E (.eqReg L r (RTm.havoc (ptAny l) r) ((ptAny l).star F))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((ptAny l).star F)) :=
  Proofs.dead_store v eff h

/-- (E5) Agreement of two contents in a heap keeps the *second* frame intact. -/
theorem cell_unique (l : Tm sig .pure Γ (.base .loc)) (a b : Tm sig .pure Γ (.base .val))
    (F : Assn (model 𝔸) Γ) :
    (((pt l a).star .top).and ((pt l b).star F)).Entails (((Assn.eq a b).and (pt l b)).star F) :=
  Proofs.cell_unique l a b F

/-- Apply a heap equation under an instruction, at its actual framed
postcondition. Covers read after read, write, allocation or a disjoint action,
and writing back the result of a read. -/
theorem after_action (f : SEOp) (x : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
    {a b : RTm (model 𝔸) (sig.etrg f :: Γ) k .reg}
    (rule : HeapRule ((((specs 𝔸).sp f).postAt x e).star F.wk) a b)
    (h : TypReg L.wk a ((((specs 𝔸).sp f).postAt x e).star F.wk))
    (h' : TypReg L.wk b ((((specs 𝔸).sp f).postAt x e).star F.wk)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op f x a) (.op f x b) ((((specs 𝔸).sp f).preAt x e).star F)) :=
  Proofs.after_action f x e rule h h'

/-- Discard an unused read without choosing a value expressible in the
original context. Existential elimination introduces the contents. -/
theorem dead_read (h : TypReg L (.op SEOp.read l r.wk) ((ptAny l).star F))
    (h' : TypReg L r ((ptAny l).star F)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l r.wk) r ((ptAny l).star F)) :=
  Proofs.dead_read h h'

/-- A cell inside the frame supplies the read value even if the preceding
instruction changes its own part. No independence oracle is needed. -/
theorem across (f : SEOp) (x : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
    (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (t : RTm (model 𝔸) (.base .val :: sig.etrg f :: Γ) k .reg)
    (h : TypReg L.wk (.op SEOp.read l.wk t) ((((specs 𝔸).sp f).postAt x e).star ((pt l v).star F).wk))
    (h' : TypReg L.wk (t.subst₁ v.wk) ((((specs 𝔸).sp f).postAt x e).star ((pt l v).star F).wk)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op f x (.op SEOp.read l.wk t)) (.op f x (t.subst₁ v.wk))
      ((((specs 𝔸).sp f).preAt x e).star ((pt l v).star F))) :=
  Proofs.across f x e l v t h h'

/-- Result of the first read. Used with `after_action` for both
read/read (substitute the first result) and read/write (write it back). -/
theorem read_cell (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk).Entails ((pt l.wk (.var .z)).star .top) :=
  Proofs.read_cell l v

/-- After a write, the stored value is the weakened operand. -/
theorem written_cell (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.write).postAt (.pair l v) .unit).star F.wk).Entails
      ((pt l.wk v.wk).star .top) :=
  Proofs.written_cell l v

/-- After allocation, the new address is the newest variable. -/
theorem allocated_cell (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.alloc).postAt v .unit).star F.wk).Entails
      ((pt (.var .z) v.wk).star .top) :=
  Proofs.allocated_cell v

/-- Base §3.9. Reading a cell and writing back its contents can have
the effect of just the read and the tail. The mode comes from the
original typing. The shorter program needs only a partial typing. -/
theorem write_back_effect {m : Mode} (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (t : RTm (model 𝔸) (.base .val :: Γ) k .reg) (a b : E.E Γ)
    (body : Der (baseSpecs 𝔸) E (.reg m L.wk (.op SEOp.write (.pair l.wk (.var .z)) t.wk)
      ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk) (E.wk a)))
    (tail : Der (baseSpecs 𝔸) E (.reg .part L.wk t
      ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk) (E.wk b))) :
    Der (baseSpecs 𝔸) E (.reg m L (.op SEOp.read l (.op SEOp.write (.pair l.wk (.var .z)) t.wk))
      ((pt l v).star F) (E.seq (E.act SEOp.read l) b)) :=
  Proofs.write_back_effect l v t a b body tail

end SSA.RuleCorrespondence
