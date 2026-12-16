module

public import Silmaril.SSA.RuleCorrespondence.Heap
public import Silmaril.SSA.RuleCorrespondence.Control

/-!
# Using the base heap equations

New derivations for Neel Krishnaswami's *ssa-v2*, `notes/lab-assertions-theory.md`
§1.9. See `NOTICES/KrishnaswamiSSA`. Store elimination needs an
equation for the continuation under **all** contents and the same frame.
-/

public section

namespace SSA.RuleCorrespondence.Proofs

open Nom SepAlg Ref SSA.Std
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ k}
  {r s : RTm (model 𝔸) Γ k .reg} {P F : Assn (model 𝔸) Γ}


/-- The unframed instance of the actual substitution-and-frame axiom rule. -/
theorem apply_rule (h : HeapRule P r s) (hr : TypReg L r P) (hs : TypReg L s P) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) := by
  have hx : (baseSpecs 𝔸).ax L r s P := ⟨h, hr, hs⟩
  have eq := Der.ax (𝓔 := E) (Subst.id Γ) Assn.emp hx
  simpa only [subst_identity, Assn.substS_id, LTyR.substS_id, LTyR.star_emp, SSA.Std.star_emp] using eq

/-- Syntactic endpoint typings discharge the two semantic typing requirements. -/
theorem derive {m n : Mode} {a b : E.E Γ} (h : HeapRule P r s)
    (hr : Der (baseSpecs 𝔸) E (.reg m L r P a))
    (hs : Der (baseSpecs 𝔸) E (.reg n L s P b)) :
    Der (baseSpecs 𝔸) E (.eqReg L r s P) := by
  exact apply_rule h (ValidReg.typ (base_sound hr)) (ValidReg.typ (base_sound hs))

variable {l : Tm sig .pure Γ (.base .loc)} (v : Tm sig .pure Γ (.base .val))

private theorem weaken_havoc (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) Γ k .reg) :
    (RTm.havoc (ptAny l) r).wk (A := .unit) = RTm.havoc (ptAny l.wk) r.wk := by
  rw [BaseStructure.wk_eq_subst, BaseStructure.subst_havoc, ← BaseStructure.wk_eq_subst]
  congr 1
  ext ⟨γ, x⟩ w
  rw [Assn.substS_ofRen]
  change (∃ u, w = Heap.single ((model 𝔸).val l _) u) ↔
    (∃ u, w = Heap.single ((model 𝔸).val l.wk _) u)
  rw [Model.val_wk', Model.renEnv_wk]

/-- Eliminate a dead store at an arbitrary typed stoup. Substitution laws
are used only to weaken the hypothesis by a name-free unit variable. -/
theorem dead_store (eff : BaseStructure.EffectSubst E)
    (h : Der (baseSpecs 𝔸) E (.eqReg L r (RTm.havoc (ptAny l) r) ((ptAny l).star F))) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.write (.pair l v) r.wk) r ((ptAny l).star F)) := by
  have hw := BaseStructure.weaken_nameFree eff h .unit (fun _ => supp_punit _)
  change Der (baseSpecs 𝔸) E (.eqReg L.wk r.wk (RTm.havoc (ptAny l) r).wk ((ptAny l).star F).wk) at hw
  rw [weaken_havoc] at hw
  have hpost : (((specs 𝔸).sp SEOp.write).postAt (.pair l v) .unit).star F.wk |>.Entails
      ((ptAny l).star F).wk := by
    rw [write_postAt]
    rintro γ w ⟨a, b, ha, hb, hj⟩
    exact ⟨a, b, ⟨_, ha⟩, hb, hj⟩
  have hc := Der.congOp (Sg := baseSpecs 𝔸) (f := SEOp.write) (v := .pair l v) (v' := .pair l v)
    (F := F) .unit (fun _ => rfl) (.conseqEq hw hpost)
  change Der (baseSpecs 𝔸) E (.eqReg L _ _ ((((specs 𝔸).sp SEOp.write).preAt (.pair l v) .unit).star F)) at hc
  rw [write_preAt] at hc
  have hs := apply_rule (E := E) (.writeHavoc l v r)
    (base_sound hc).2.1.typ (base_sound h).2.1.typ
  exact hc.transReg (hs.transReg h.symmReg)

/-- (E5) Agreement of two contents in a heap keeps the *second* frame intact. -/
theorem cell_unique (l : Tm sig .pure Γ (.base .loc)) (a b : Tm sig .pure Γ (.base .val))
    (F : Assn (model 𝔸) Γ) :
    (((pt l a).star .top).and ((pt l b).star F)).Entails (((Assn.eq a b).and (pt l b)).star F) := by
  rintro γ w ⟨⟨p, _, rfl, _, j⟩, q, f, rfl, hf, j'⟩
  have eq := (Heap.join_val j (single_val_self _ _)).symm.trans (Heap.join_val j' (single_val_self _ _))
  exact ⟨_, f, ⟨Option.some.inj eq, rfl⟩, hf, j'⟩

/-- Apply a heap equation under an instruction, at its actual framed
postcondition. Covers read after read, write, allocation or a disjoint action,
and writing back the result of a read. -/
theorem after_action (f : SEOp) (x : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
    {a b : RTm (model 𝔸) (sig.etrg f :: Γ) k .reg}
    (rule : HeapRule ((((specs 𝔸).sp f).postAt x e).star F.wk) a b)
    (h : TypReg L.wk a ((((specs 𝔸).sp f).postAt x e).star F.wk))
    (h' : TypReg L.wk b ((((specs 𝔸).sp f).postAt x e).star F.wk)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op f x a) (.op f x b) ((((specs 𝔸).sp f).preAt x e).star F)) := by
  exact Der.congOp (Sg := baseSpecs 𝔸) (v := x) (F := F) e (fun _ => rfl) (apply_rule rule h h')

private theorem subst_drop {A : sig.Ty} (r : RTm (model 𝔸) Γ k .reg) (x : Tm sig .pure Γ A) :
    r.wk.subst₁ x = r := by
  rw [RTm.subst₁, BaseStructure.wk_eq_subst, BaseStructure.subst_subst,
    Subst.wk_comp_cons, subst_identity]

private theorem wk_read (l : Tm sig .pure Γ (.base .loc)) (r : RTm (model 𝔸) Γ k .reg) :
    (RTm.op SEOp.read l r.wk).wk (A := (.base SBase.val : sig.Ty)) = .op SEOp.read l.wk r.wk.wk := by
  rw [BaseStructure.wk_eq_subst, RTm.subst, BaseStructure.subst_wk, ← BaseStructure.wk_eq_subst,
    Tm.subst_ofRen]

/-- Discard an unused read without choosing a value expressible in the
original context. Existential elimination introduces the contents. -/
theorem dead_read (h : TypReg L (.op SEOp.read l r.wk) ((ptAny l).star F))
    (h' : TypReg L r ((ptAny l).star F)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op SEOp.read l r.wk) r ((ptAny l).star F)) := by
  let A : sig.Ty := .base .val
  let Q : Assn (model 𝔸) (A :: Γ) := (pt l.wk (.var .z)).star F.wk
  have sub : Q.Entails ((ptAny l).star F).wk := by
    rintro ⟨γ, a⟩ w ⟨u, g, hu, hg, hj⟩
    rw [mem_pt, val_wk', Ref.val_var_z] at hu
    exact ⟨u, g, ⟨a, hu⟩, hg, hj⟩
  have extend : ∀ t : RTm (model 𝔸) Γ k .reg, TypReg L t ((ptAny l).star F) → TypReg L.wk t.wk Q := by
    intro t ht ⟨γ, a⟩
    rw [RTm.den_wk, LTyR.post_wk]
    exact fun w hw => ht γ w (sub (γ, a) hw)
  have rule : HeapRule Q (RTm.op SEOp.read l r.wk).wk r.wk := by
    rw [wk_read]
    have e := HeapRule.read (P := Q) l.wk (.var .z) r.wk.wk (by
      rintro γ w ⟨u, g, hu, _, hj⟩
      exact ⟨u, g, hu, trivial, hj⟩)
    rwa [subst_drop] at e
  refine .conseqEq (.exEq (apply_rule rule (extend _ h) (extend _ h'))) ?_
  rintro γ w ⟨u, g, ⟨a, ha⟩, hg, hj⟩
  refine ⟨a, u, g, ?_, hg, hj⟩
  rwa [mem_pt, val_wk', Ref.val_var_z]

/-- A cell inside the frame supplies the read value even if the preceding
instruction changes its own part. No independence oracle is needed. -/
theorem across (f : SEOp) (x : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs 𝔸).sp f).G)
    (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (t : RTm (model 𝔸) (.base .val :: sig.etrg f :: Γ) k .reg)
    (h : TypReg L.wk (.op SEOp.read l.wk t) ((((specs 𝔸).sp f).postAt x e).star ((pt l v).star F).wk))
    (h' : TypReg L.wk (t.subst₁ v.wk) ((((specs 𝔸).sp f).postAt x e).star ((pt l v).star F).wk)) :
    Der (baseSpecs 𝔸) E (.eqReg L (.op f x (.op SEOp.read l.wk t)) (.op f x (t.subst₁ v.wk))
      ((((specs 𝔸).sp f).preAt x e).star ((pt l v).star F))) := by
  refine after_action f x e (.read _ _ t ?_) h h'
  rintro ⟨γ, a⟩ w ⟨u, _, _, ⟨cell, rest, hc, _, jc⟩, ju⟩
  obtain ⟨g, _, j⟩ := join_assoc jc (join_comm ju)
  refine ⟨cell, g, ?_, trivial, j⟩
  rw [mem_pt, val_wk', val_wk']
  exact hc

/-- Result of the first read. Used with `after_action` for both
read/read (substitute the first result) and read/write (write it back). -/
theorem read_cell (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.read).postAt l v).star F.wk).Entails ((pt l.wk (.var .z)).star .top) := by
  rw [read_postAt]
  rintro ⟨γ, x⟩ _ ⟨a, b, ⟨hx, ha⟩, _, hj⟩
  refine ⟨a, b, ?_, trivial, hj⟩
  change x = (model 𝔸).val v γ at hx
  rw [mem_pt, Model.val_wk', Ref.val_var_z, hx]
  exact ha

/-- After a write, the stored value is the weakened operand. -/
theorem written_cell (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.write).postAt (.pair l v) .unit).star F.wk).Entails
      ((pt l.wk v.wk).star .top) := by
  rw [write_postAt]
  rintro ⟨γ, x⟩ _ ⟨a, b, ha, _, hj⟩
  refine ⟨a, b, ?_, trivial, hj⟩
  rw [mem_pt, Model.val_wk', Model.val_wk']
  exact ha

/-- After allocation, the new address is the newest variable. -/
theorem allocated_cell (v : Tm sig .pure Γ (.base .val)) :
    ((((specs 𝔸).sp SEOp.alloc).postAt v .unit).star F.wk).Entails
      ((pt (.var .z) v.wk).star .top) := by
  rintro ⟨γ, x⟩ _ ⟨a, b, ha, _, hj⟩
  refine ⟨a, b, ?_, trivial, hj⟩
  rw [mem_pt, Ref.val_var_z, Model.val_wk']
  exact ha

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
      ((pt l v).star F) (E.seq (E.act SEOp.read l) b)) := by
  have d := derive (.writeSame l.wk (.var .z) t (read_cell l v)) body tail
  have eq := Der.congOp (Sg := baseSpecs 𝔸) (f := SEOp.read) (v := l) (F := F) v (fun _ => rfl) d
  exact .eqEffectReg (Der.op (Sg := baseSpecs 𝔸) (f := SEOp.read) l v body) eq
    (Der.op (Sg := baseSpecs 𝔸) (f := SEOp.read) l v tail)

end SSA.RuleCorrespondence.Proofs
