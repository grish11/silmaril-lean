module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Source

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
open OpenCall (Program ScalarRel seq overwrite)
open PhaseScheduler (Model runtimePool)
open PhaseScheduler.Peer (Separate)
open Concurrent (PoolSafe)
open Callee.Read (nestedBind AccessEffect)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)

private theorem weaken {ranks : Ranks} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {n k : Nat} {a b : Source.Expr} (bound : n ≤ k) (related : Body ranks reads writes rel n a b) :
    Body ranks reads writes rel k a b := by
  induction related with
  | flat body => exact .flat body
  | invoke lookup less args => exact .invoke lookup (Nat.lt_of_lt_of_le less bound) args
  | bind _ ih => exact .bind ih
  | sequence _ _ ih after => exact .sequence ih after

private theorem result_pair {ranks : Ranks} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {n : Nat} {a b : Source.Expr} {result : Source.Result}
    (body : Body ranks reads writes rel n a b) (value : a.toResult = some result) :
    ∃ v w, a = .val [v] ∧ b = .val [w] ∧ rel v w := by
  cases body with
  | flat body => cases body <;> first | exact ⟨_, _, rfl, rfl, by assumption⟩ | cases value
  | _ => cases value

theorem prim {target source : Program} {ranks : Ranks} {reads writes : Sparse.Place → Prop}
    {rel : ScalarRel} {view : HeapletView} {owners : CallMap} {loc : Location}
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables target source ranks reads writes rel)
    (world : StateRel rel view owners t s)
    (read : ReadSites reads view owners loc t s)
    (write : ∀ p, writes p → Callee.PublicStore view owners loc t s p)
    (body : Body ranks reads writes rel n a b) (running : a.toResult = none) :
    ∃ c d t' s', Source.PrimStep (Allocation.Head target) a t c t' [] ∧
      Source.PrimStep (Allocation.Head source) b s d s' [] ∧
      Body ranks reads writes rel n c d ∧ AccessEffect writes rel t s t' s' := by
  induction body with
  | flat flat =>
    obtain ⟨c, d, t', s', et, es, rest, effect, _⟩ := body_plan (programT := target) (programS := source) (fun impossible => Bool.noConfusion impossible) world read write flat running
    exact ⟨c, d, t', s', et, es, .flat rest, effect⟩
  | invoke lookup less args =>
    obtain ⟨ft, fs, ht, hs, pair⟩ := tables.installed lookup
    exact ⟨_, _, t, s, dispatch_head ht, dispatch_head hs, weaken (Nat.le_of_lt less) (pair args), .pure⟩
  | @bind a b body ih =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', et, es, after, effect⟩ := ih ready
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) et,
        Source.prim_step_fill (.letRhs (some "nested") (.var "nested")) es, .bind after, effect⟩
    | some result =>
      obtain ⟨v, w, rfl, rfl, values⟩ := result_pair body ready
      exact ⟨_, _, t, s, child_return v, child_return w, .flat (.ret values), .pure⟩
  | @sequence a b kT kS body rest ih _ =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', et, es, after, effect⟩ := ih ready
      exact ⟨_, _, t', s', Source.prim_step_fill (.letRhs none kT) et,
        Source.prim_step_fill (.letRhs none kS) es, .sequence after rest, effect⟩
    | some result =>
      obtain ⟨v, w, rfl, rfl, _⟩ := result_pair body ready
      exact ⟨kT, kS, t, s, bind_head (binder := none), bind_head (binder := none), rest, .pure⟩

private def PostCode : Source.Expr → Prop
  | .initCall | .alloc _ | .retag .. => False
  | .letE _ a b | .write a b | .call a b => PostCode a ∧ PostCode b
  | .copy a | .deref a _ | .free a | .endCall a => PostCode a
  | .val _ | .place _ | .var _ => True
  | _ => False

private theorem value_code (arg : Source.Result) : PostCode arg.toExpr := by
  cases arg <;> trivial

private theorem flat_post {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (body : Callee.Read.BodyUsing reads writes rel a b) :
    PostCode a ∧ PostCode b := by
  change Callee.Read.BodyAt reads writes rel false a b at body
  generalize eq : false = d at body
  induction body with
  | ret => exact ⟨trivial, trivial⟩
  | bind | last => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | read _ _ ih | discard _ _ ih | stored _ ih => exact ⟨⟨trivial, (ih eq).1⟩, ⟨trivial, (ih eq).2⟩⟩
  | store _ _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, (ih eq).1⟩, ⟨⟨trivial, trivial⟩, (ih eq).2⟩⟩
  | invoke | child => cases eq

private theorem body_post {ranks : Ranks} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {n : Nat} {a b : Source.Expr} (body : Body ranks reads writes rel n a b) :
    PostCode a ∧ PostCode b := by
  induction body with
  | flat body => exact flat_post body
  | invoke => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | bind _ ih => exact ⟨⟨ih.1, trivial⟩, ⟨ih.2, trivial⟩⟩
  | sequence _ _ ih next => exact ⟨⟨ih.1, next.1⟩, ⟨ih.2, next.2⟩⟩

private theorem focus_post (frames : List Source.Frame) {e : Source.Expr}
    (code : PostCode (Source.fill frames e)) : PostCode e := by
  induction frames generalizing e with
  | nil => exact code
  | cons frame frames ih =>
    have inside := ih code
    cases frame <;> simp only [Source.Frame.fill, PostCode] at inside
    all_goals first | exact inside | exact inside.1 | exact inside.2 | exact False.elim inside

private theorem post_coverage {program : Program} {s t : Sparse.State} {a : Source.Expr} {out : Thread}
    (code : PostCode a) (step : Scheduled.Step program s a out t) :
    Activation.Step program s a out t := by
  rcases Scheduled.step_coverage step with ordinary | ⟨⟨frames, redex, rfl, event⟩, _⟩
  · exact ordinary
  · have focus := focus_post frames code
    cases event <;> exact focus.elim

private theorem rest_post (m : Model) : PostCode m.restGT ∧ PostCode m.restGS :=
  by simp [PhaseScheduler.Model.restGT, PhaseScheduler.Model.restGS, OpenCall.afterG, seq, Example18.exit, PostCode]

theorem advance {m : Model} {reads : Sparse.Place → Prop} {ranks : Ranks} {root : Nat}
    {a b : Source.Expr} {t s : Sparse.State}
    (tables : Tables m.targetProgram m.sourceProgram ranks reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram ranks root m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (held : ActiveReaderUsing m reads t s)
    (pending : Pending m reads ranks root a b) :
    CallAdvance m (Pending m reads ranks root) (ActiveReaderUsing m reads)
      m.restGT m.restGS a b t s := by
  have liftSteps {a b c d : Source.Expr} {t' s' : Sparse.State}
      (codeT : PostCode a) (codeS : PostCode b)
      (target : Source.PrimStep (Allocation.Head m.targetProgram) a t c t' [])
      (source : Source.PrimStep (Allocation.Head m.sourceProgram) b s d s' [])
      (after : ReaderNext (Pending m reads ranks root) m.restGT m.restGS
        (asThread (seq c m.restGT)) (asThread (seq d m.restGS)))
      (effect : AccessEffect m.allowed m.scalarRel t s t' s') :
      CallAdvance m (Pending m reads ranks root) (ActiveReaderUsing m reads) m.restGT m.restGS a b t s := by
    obtain ⟨step, unique⟩ := checked [.letRhs none m.restGT] target
    have stepS := (checked [.letRhs none m.restGS] source).1
    refine ⟨_, _, _, _, post_coverage ⟨codeT, (rest_post m).1⟩ step,
      fun actual => unique ((Scheduled.activation_step_iff ⟨_, _, actual⟩).mpr actual),
      post_coverage ⟨codeS, (rest_post m).2⟩ stepS, after, ?_⟩
    cases effect with
    | pure => exact ⟨held, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
    | @store p v w allowed values =>
      let permit := held.held.world.writes p allowed
      obtain ⟨_, atT⟩ := Option.isSome_iff_exists.mp permit.allocatedT
      obtain ⟨_, atS⟩ := Option.isSome_iff_exists.mp permit.allocatedS
      refine ⟨overwrite_active_sites (separate p allowed) values atT atS held, ?_⟩
      intro q policy
      have apart : q.location ≠ p.location := fun eq => policy.callees p allowed (congrArg Prod.fst eq)
      exact
        ⟨⟨by simp [overwrite, apart], rfl⟩,
         ⟨by simp [overwrite, apart], rfl⟩⟩
  cases pending with
  | dispatch =>
    obtain ⟨_, _, lookupT, lookupS, body⟩ := entry
    exact liftSteps ⟨trivial, value_code m.argGT⟩ ⟨trivial, value_code m.argGS⟩ (dispatch_head lookupT) (dispatch_head lookupS) (.same (.body body)) .pure
  | @body a b body =>
    cases ready : a.toResult with
    | none =>
      obtain ⟨c, d, t', s', stepT, stepS, next, effect⟩ :=
        prim tables held.held.world.framed.related held.g held.held.world.writes body ready
      exact liftSteps (body_post body).1 (body_post body).2 stepT stepS (.same (.body next)) effect
    | some result =>
      obtain ⟨v, w, rfl, rfl, _⟩ := result_pair body ready
      have bind {program : Program} (state : Sparse.State) (value : Sparse.Scalar) (rest : Source.Expr) :
          Source.PrimStep (Allocation.Head program) (seq (.val [value]) rest) state rest state [] :=
        bind_head (binder := none)
      obtain ⟨step, unique⟩ := checked [] (bind (program := m.targetProgram) t v m.restGT)
      have stepS := (checked [] (bind (program := m.sourceProgram) s w m.restGS)).1
      refine ⟨_, _, t, s, post_coverage ⟨trivial, (rest_post m).1⟩ step,
        fun actual => unique ((Scheduled.activation_step_iff ⟨_, _, actual⟩).mpr actual),
        post_coverage ⟨trivial, (rest_post m).2⟩ stepS, ?_, held, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
      exact .done

theorem tail_caller {m : Model} {reads : Sparse.Place → Prop} {ranks : Ranks} {root : Nat}
    (tables : Tables m.targetProgram m.sourceProgram ranks reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram ranks root m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    PhysicalCaller m (Tail m reads ranks root) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) :=
  physical_caller ⟨fun p h => (separate p h).protectedBlock, zero, .dispatch,
    fun _ impossible => impossible.elim, fun held pending => advance tables entry separate held pending⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
