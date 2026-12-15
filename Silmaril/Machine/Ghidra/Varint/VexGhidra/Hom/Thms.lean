module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Transition
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Laws
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Lift
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Macro
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Transition

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

theorem forward {bs is} : toCodec bs = some is ↔ Paired bs is := Proofs.forward

theorem backward {is bs} : toVex is = some bs ↔ Paired bs is := Proofs.backward

/-- Both exact syntax round trips, including ordering and marker metadata. -/
theorem inverse {bs is} : toCodec bs = some is ↔ toVex is = some bs :=
  forward.trans backward.symm

theorem unit : toCodec [] = some [] ∧ toVex [] = some [] := ⟨rfl,rfl⟩

theorem codec_append (a b : List Raw.Block) :
    toCodec (a ++ b) = (toCodec a).bind fun u => (toCodec b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem vex_append (a b : List Codec.Instr) :
    toVex (a ++ b) = (toVex a).bind fun u => (toVex b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem Program.append {f bs is cs js} (h : Program f bs is) (k : Program f cs js) :
    Program f (bs ++ cs) (is ++ js) := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step ih

theorem rejectV {bs} : toCodec bs = none ↔ ¬ ∃ is, Paired bs is := by
  simp only [← forward]
  cases toCodec bs <;> simp

theorem rejectC {is} : toVex is = none ↔ ¬ ∃ bs, Paired bs is := by
  simp only [← backward]
  cases toVex is <;> simp

theorem simulation {bs is} (h : Paired bs is) : Program regs bs is := Proofs.program h

theorem run {f bs is}
    (h : Program f bs is) (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe f (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (f g) s :=
  Proofs.run h l n pc g s

theorem preserves {bs is} (h : toCodec bs = some is ∨ toVex is = some bs)
    (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe regs (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (regs g) s :=
  run (simulation (h.elim forward.mp backward.mp)) l n pc g s

theorem aligned {B R limit bs is l pc g r}
    (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r) (s : Codec.State) (n : Nat) :
    ∃ m, n ≤ m ∧ m ≤ limit * n ∧
      Result R (execute .withMemory bs l n pc g s) (Codec.execute is l m pc r s) :=
  Proofs.aligned h hb hr s n

theorem single {f bs is l} (h : Program f bs is) :
    Macro (fun _ => True) (fun g r => f g = r) 1 bs is l :=
  Proofs.single h

theorem reflects {B R limit bs is l n pc r s t u g}
    (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hc : Codec.execute is l n pc r s = .ok (t,u)) :
    ∃ a, execute .withMemory bs l n pc g s = .ok (a,u) ∧ R a t :=
  Proofs.reflects h hb hr hc

theorem transports {B R limit bs is l pc g r n s a u}
    (h : Macro B R limit bs is l) (hb : B pc) (hr : R g r)
    (hv : execute .withMemory bs l n pc g s = .ok (a,u)) :
    ∃ t, Codec.execute is l (limit*n) pc r s = .ok (t,u) ∧ R a t :=
  Proofs.transports h hb hr hv

theorem roundV {B R k bs is l C S j cs n pc g s v u z r}
    (a : Macro B R k bs is l) (b : Macro C S j cs is l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S z r)
    (hv : execute .withMemory bs l n pc g s = .ok (v,u)) :
    ∃ w t, execute .withMemory cs l (k*n) pc z s = .ok (w,u) ∧ R v t ∧ S w t :=
  Proofs.roundV a b hp hq hr hs hv

theorem roundC {B R k bs is l C S j js n pc r s v u z g}
    (a : Macro B R k bs is l) (b : Macro C S j bs js l)
    (hp : B pc) (hq : C pc) (hr : R g r) (hs : S g z)
    (hc : Codec.execute is l n pc r s = .ok (v,u)) :
    ∃ w t, Codec.execute js l (j*n) pc z s = .ok (w,u) ∧ R t v ∧ S t w :=
  Proofs.roundC a b hp hq hr hs hc

theorem splitReturn {l} (p : Nat) (R : Rel) :
    Macro (· = p) R 2 [(Node.mk p 1 .ret).vex]
      [⟨p,1,[]⟩,(Node.mk (p+1) 1 .ret).codec] l :=
  Proofs.splitReturn p R

/-! Sequential composition and variable fuel on both sides. -/

theorem identityRelated {X W Y Z} (A : X → W → Prop) (T : Y → Z → Prop) :
    Commutes A T Sum.inl Sum.inl := fun _ _ h => h

theorem continueAt {X Y x q} {f : Transition X Y} (h : f x = Sum.inl q) (g : Transition X Y) :
    seq f g x = g q := by rw [seq, h]

theorem absorb {X Y x y} {f : Transition X Y} (h : f x = Sum.inr y) (g : Transition X Y) :
    seq f g x = .inr y := by rw [seq, h]

theorem identity {X Y} (f : Transition X Y) : seq Sum.inl f = f ∧ seq f Sum.inl = f :=
  Proofs.identity f

theorem assoc {X Y} (f g h : Transition X Y) : seq (seq f g) h = seq f (seq g h) :=
  Proofs.assoc f g h

theorem compose {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop} {f g u v}
    (h : Commutes A T f g) (k : Commutes A T u v) :
    Commutes A T (seq f u) (seq g v) :=
  Proofs.compose h k

theorem walkAdd {X Y} (f : Transition X Y) (m n : Nat) :
    walk f (m+n) = seq (walk f m) (walk f n) :=
  Proofs.walkAdd f m n

theorem reverseChunks {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop} {a b f g}
    (h : Chunks A T a b f g) :
    Chunks (fun w x => A x w) (fun z y => T y z) b a g f :=
  Proofs.reverseChunks h

theorem terminal {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop} {a b f g n x y w}
    (h : Chunks A T a b f g) (hx : A x w) (hy : walk f n x = .inr y) :
    ∃ z, walk g (b*n) w = .inr z ∧ T y z :=
  Proofs.terminal h hx hy

theorem outcomes {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop}
    {O : Sort _} {left : Y → O} {right : Z → O} {a b f g x o w}
    (h : Chunks A T a b f g) (hx : A x w)
    (agree : ∀ y z, T y z → left y = right z) :
    Outcomes f left x o ↔ Outcomes g right w o :=
  Proofs.outcomes h hx agree

theorem vExecute (bs : List Raw.Block) (l : Codec.Layout) (n p : Nat) (g : Guest) (s : Codec.State) :
    execute .withMemory bs l n p g s =
      finish (.error .exhausted) (walk (vMove bs l) n (p,g,s)) :=
  Proofs.vExecute bs l n p g s

theorem cExecute (is : List Codec.Instr) (l : Codec.Layout) (n p : Nat) (r : Codec.Regs) (s : Codec.State) :
    Codec.execute is l n p r s =
      finish (.error .exhausted) (walk (cMove is l) n (p,r,s)) :=
  Proofs.cExecute is l n p r s

theorem pathWalk {is l k p r s out} (h : Path is l k p r s out) :
    walk (cMove is l) k (p,r,s) = cOut out :=
  Proofs.pathWalk h

theorem chunksOfMacro {B R k bs is l} (h : Macro B R k bs is l) : Blocks B R 1 k bs is l :=
  Proofs.chunksOfMacro h

theorem splitVex (l : Codec.Layout) :
    Blocks (· = 0) (fun g r => regs g = r) 2 1
      [(Node.mk 0 1 (.jump 1)).vex,(Node.mk 1 1 .ret).vex] [(Node.mk 0 1 .ret).codec] l :=
  Proofs.splitVex l

theorem executionSets {B R a b bs is l O p g r} (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (left : Exit Fault Guest → O) (right : Exit Codec.Fault Codec.Regs → O)
    (agree : ∀ y z, Result R y z → left y = right z) (s : Codec.State) (o : O) :
    (∃ n, left (execute .withMemory bs l n p g s) = o) ↔
    (∃ m, right (Codec.execute is l m p r s) = o) :=
  Proofs.executionSets h hp hr left right agree s o

theorem projectedSets {B f a b bs is l p} (h : Blocks B (fun g r => f g = r) a b bs is l) (hp : B p)
    (g : Guest) (s : Codec.State) (o : Exit Codec.Fault Codec.Regs) :
    (∃ n, observe f (execute .withMemory bs l n p g s) = o) ↔
    (∃ m, Codec.execute is l m p (f g) s = o) :=
  Proofs.projectedSets h hp g s o

theorem setReturn (l : Codec.Layout) :
    Blocks (· = 0) (fun g r => regs g = r) 2 3
      [(Node.mk 0 1 (.set 7)).vex,(Node.mk 1 1 .ret).vex]
      [(Node.mk 0 1 (.set 7)).codec,⟨1,1,[]⟩,(Node.mk 2 1 .ret).codec] l :=
  Proofs.setReturn l

theorem successfulV {B R a b bs is l n p g s v u r} (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (hv : execute .withMemory bs l n p g s = .ok (v,u)) :
    ∃ t, Codec.execute is l (b*n) p r s = .ok (t,u) ∧ R v t :=
  Proofs.successfulV h hp hr hv

theorem successfulC {B R a b bs is l n p r s t u g} (h : Blocks B R a b bs is l) (hp : B p) (hr : R g r)
    (hc : Codec.execute is l n p r s = .ok (t,u)) :
    ∃ v, execute .withMemory bs l (a*n) p g s = .ok (v,u) ∧ R v t :=
  Proofs.successfulC h hp hr hc

theorem splitCodec {l} (p : Nat) (R : Rel) :
    Blocks (· = p) R 1 2 [(Node.mk p 1 .ret).vex]
      [⟨p,1,[]⟩,(Node.mk (p+1) 1 .ret).codec] l :=
  chunksOfMacro (splitReturn p R)

theorem acceptedBlocks {bs is l} (h : toCodec bs = some is ∨ toVex is = some bs) :
    Blocks (fun _ => True) (fun g r => regs g = r) 1 1 bs is l :=
  chunksOfMacro (single (simulation (h.elim forward.mp backward.mp)))


theorem lockstep {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop} {f g}
    (h : Chunks A T 1 1 f g) : Commutes A T f g := Proofs.lockstep h

theorem acceptedMoves {bs is l} (h : toCodec bs = some is ∨ toVex is = some bs) :
    Commutes (At (fun _ => True) (fun g r => regs g = r)) (Result (fun g r => regs g = r))
      (vMove bs l) (cMove is l) :=
  lockstep (acceptedBlocks h)

theorem terminates {X W Y Z : Type} {A : X → W → Prop} {T : Y → Z → Prop} {a b f g x w}
    (h : Chunks A T a b f g) (hx : A x w) :
    (∃ n y, walk f n x = .inr y) ↔ (∃ m z, walk g m w = .inr z) := by
  simpa [Outcomes] using
    (outcomes h hx (left := fun _ => ()) (right := fun _ => ()) (o := ()) (fun _ _ _ => rfl))

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
