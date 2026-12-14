module

public import Silmaril.Semantics.While.Expressions.Thms
public import Silmaril.Semantics.While.Syntax.Thms
public import Silmaril.Semantics.BrookesRA.Ground.Thms

/-! Finite may-termination for the common parallel WHILE syntax.
Each shared variable occurrence is a separate acquire. Operators are strict,
left to right, including Boolean connectives. -/

@[expose] public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.While

open Silmaril.Semantics.While
variable {L V S X Y A G : Type} {M : Model}

def empty : Behavior L V M X where
  accepts := fun _ _ => False
  valid := False.elim
  stable := fun h _ _ => h.elim
  small := Set.countable_empty.mono (fun _ h => h.choose_spec.elim)

def union (P : Nat → Behavior L V M X) : Behavior L V M X where
  accepts := fun t x => ∃ n, (P n).accepts t x
  valid := fun ⟨n, h⟩ => (P n).valid h
  stable := fun ⟨n, h⟩ r v => ⟨n, (P n).stable h r v⟩
  small := (Set.countable_iUnion (fun n => (P n).small)).mono (by
    rintro x ⟨t, n, h⟩
    exact Set.mem_iUnion.mpr ⟨n, t, h⟩)

abbrev Action (L V : Type) (M : Model) (S : Type) := Source.Term L V M S S

def sequence (p q : Action L V M S) : Action L V M S := fun s => bind (p s) q

def branch (test : Source.Term L V M S Bool) (p q : Action L V M S) : Action L V M S :=
  fun s => bind (test s) fun b => if b then p s else q s

/-- Bound the number of guard evaluations, including the final false test. -/
def approx (test : Source.Term L V M S Bool) (body : Action L V M S) :
    Nat → Action L V M S
  | 0 => fun _ => empty
  | n + 1 => branch test (sequence body (approx test body n)) ret

def loop (test : Source.Term L V M S Bool) (body : Action L V M S) : Action L V M S :=
  fun s => union (fun n => approx test body n s)

/-- Fork copies the private input. Only the explicit join combines the
two private results. Shared memory is threaded by the RA shuffle. -/
def fork (merge : S → S → S → S) (p q : Action L V M S) : Action L V M S :=
  fun s => bind (parallel (p s) (q s)) fun z => ret (merge s z.1 z.2)

def denote (act : A → Action L V M S) (test : G → Source.Term L V M S Bool)
    (merge : S → S → S → S) : Syntax.PCmd A G → Action L V M S :=
  Syntax.PCmd.fold ret act sequence (fun g => branch (test g))
    (fun g => loop (test g)) (fork merge)

def binary (op : X → X → Y) (l r : Behavior L V M X) : Behavior L V M Y :=
  bind l fun x => bind r fun y => ret (op x y)

def value [Countable V] : VExpr L V → Behavior L V M V
  | .val v => ret v
  | .var l => load l
  | .bin op l r => binary op (value l) (value r)

def guard [Countable V] : BExpr L V → Behavior L V M Bool
  | .lit b => ret b
  | .rel op l r => binary op (value l) (value r)
  | .not p => bind (guard p) fun b => ret (!b)
  | .conn op l r => binary op (guard l) (guard r)

def atom [Countable V] (extra : X → Behavior L V M Unit) : Atom L V X → Behavior L V M Unit
  | .assign l e => bind (value e) (store l)
  | .extra x => extra x

def program [Countable V] (extra : X → Behavior L V M Unit) (c : PProgram L V X) :
    Behavior L V M Unit :=
  denote (fun a _ => atom extra a) (fun g _ => guard g) (fun _ _ _ => ()) c ()

/-- Observe a byte (or a generic value) by loading after the final join. -/
def readsAfter [Countable V] (extra : X → Behavior L V M Unit) (c : PProgram L V X)
    (l : L) (a : View L) (μ : Memory L V) (x : V) : Prop :=
  observes (bind (program extra c) fun _ => load l).accepts a μ x

/-- Loop-free control expressed by typed semantic combinators. This relation
takes leaf denotations and private merge as parameters. It does not expand
shared expressions, literals or Fig. 4 let syntax into paper terms. -/
inductive Fragment (act : A → Action L V M S) (test : G → Source.Term L V M S Bool)
    (merge : S → S → S → S) : Syntax.PCmd A G → Source.Term L V M S S → Prop where
  | skip : Fragment act test merge .skip (Source.var id)
  | atom (a) : Fragment act test merge (.atom a) (act a)
  | seq {c d p q} : Fragment act test merge c p → Fragment act test merge d q →
      Fragment act test merge (.seq c d) (Source.matchValue p (fun ctx => q ctx.2))
  | ite (g) {c d p q} : Fragment act test merge c p → Fragment act test merge d q →
      Fragment act test merge (.ite g c d)
        (Source.matchValue (test g) (fun ctx => if ctx.2 then p ctx.1 else q ctx.1))
  | par {c d p q} : Fragment act test merge c p → Fragment act test merge d q →
      Fragment act test merge (.par c d)
        (Source.matchValue (Source.fork p q) (Source.var fun ctx => merge ctx.1 ctx.2.1 ctx.2.2))

end Silmaril.Semantics.BrookesRA.While
