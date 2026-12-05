module

import all Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Thms
public import Silmaril.Logic.Temporal.TLA.Resolution.Names
public import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs
public meta import Lean

namespace Silmaril.Logic.Temporal.TLA.DataElab.SequenceSlicesSource

open Resolution Data.Tagged Sequences.Slices

private meta abbrev root : ModuleId := "fixture/SlicesSource"

meta section

open Lean
open Elab.Term (TermElabM)

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def standards : TermElabM Standards :=
  return ⟨← parse (include_str "Fixtures/standard/Naturals.tla"),
    ← parse (include_str "Fixtures/standard/Sequences.tla")⟩

private def imports : ImportMap :=
  [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]

private def resolveFixture (source : Surface.Module) (sources : Registry := [])
    (links : ImportMap := imports) : TermElabM Checked := do
  ofExcept ((resolve (← standards) ((root, .parsed source links) :: sources) root).mapError reprStr)

private def lower (checked : Checked) (name : String) : TermElabM (Term signature .collections) := do
  let some binding := (checked.registry.moduleAt root).bind (·.bindingAt (.ident name))
    | throwError "missing definition {name}"
  let result ← ofExcept ((checked.lowerState 48 binding.id).mapError reprStr)
  return result.term

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private partial def quoteTerm (term : Term signature .collections) : TermElabM Lean.Expr := do
  let head := fun ctor => mkApp2 (mkConst ctor) (mkConst ``signature) (mkConst ``Fragment.collections)
  let node := fun ctor args => mkAppN (head ctor) args
  let terms := fun args => do Meta.mkListLit (head ``Term) (← args.mapM quoteTerm)
  let enabled ← Meta.mkEqRefl (mkConst ``Fragment.collections)
  match term with
  | .numeral n => return node ``Term.numeral #[toExpr n]
  | .boolean b => return node ``Term.boolean #[toExpr b]
  | .witness slot => return node ``Term.witness #[toExpr slot]
  | .flexible id => return node ``Term.flexible #[toExpr id]
  | .eq negated left right =>
    return node ``Term.eq #[toExpr negated, ← quoteTerm left, ← quoteTerm right]
  | .ite c yes no => return node ``Term.ite #[← quoteTerm c, ← quoteTerm yes, ← quoteTerm no]
  | .tuple _ args => return node ``Term.tuple #[enabled, ← terms args]
  | .graphDomain _ arg => return node ``Term.graphDomain #[enabled, ← quoteTerm arg]
  | .index _ fn key => return node ``Term.index #[enabled, ← quoteTerm fn, ← quoteTerm key]
  | .choose slot (some bound) body =>
    return node ``Term.choose #[toExpr slot, ← Meta.mkAppM ``Option.some #[← quoteTerm bound],
      ← quoteTerm body]
  | .function _ site binder slot bound body =>
    return node ``Term.function #[enabled, toExpr site, toExpr binder, toExpr slot,
      ← quoteTerm bound, ← quoteTerm body]
  | .external id arity _ args =>
    let admitted ← Meta.mkDecideProof
      (← Meta.mkEq (mkApp (mkConst ``signature) (toExpr id)) (← Meta.mkAppM ``Option.some #[toExpr arity]))
    return node ``Term.external #[toExpr id, toExpr arity, admitted, ← terms args]
  | _ => throwError "unexpected lowered term: {reprStr term}"

private def emit (name : String) : TermElabM Lean.Expr := do
  let checked ← resolveFixture (← parse (include_str "Fixtures/SlicesSource.tla"))
  quoteTerm (← lower checked name)

private def decoyId : ModuleId := "fixture/decoy/Sequences"

/-- A module named Sequences under another identity keeps its own bodies. -/
private def emitDecoy (name : String) : TermElabM Lean.Expr := do
  let decoy ← parse "---- MODULE Sequences ----\ns \\o t == 5\nSubSeq(s, m, n) == 7\n===="
  let source ← parse ("---- MODULE Decoy ----\nEXTENDS Sequences\n" ++
    "Joined == <<1>> \\o <<2>>\nSliced == SubSeq(<<1>>, 1, 1)\n====")
  let checked ← resolveFixture source [(decoyId, .parsed decoy [])] [("Sequences", decoyId)]
  let uses := ((checked.registry.moduleAt root).map (·.references.map (·.2.target))).getD []
  for unit in [0, 1] do
    unless uses.contains (.declared ⟨decoyId, [.unit unit]⟩) do
      throwError "decoy declaration {unit} is not the resolved origin"
  if uses.any (fun id => match id with
      | .declared site => site.moduleId == Sequences.sequencesId | _ => false) then
    throwError "a decoy reference resolved to the pinned Sequences module"
  quoteTerm (← lower checked name)

private def expectLowering (checked : Checked) (unit : Nat) (expected : BindingId) : TermElabM Unit := do
  let result := checked.lowerState 48 (.declared ⟨root, [.unit unit]⟩)
  match result with
  | .error (.lowering ⟨_, .missingPrimitive rejected⟩)
  | .error (.lowering ⟨_, .unsupportedPrimitiveSignature rejected⟩) =>
    unless rejected == expected do throwError "unit {unit} rejected {reprStr rejected}"
  | _ => throwError "unit {unit} was not rejected at {reprStr expected}: {reprStr (result.map (·.term))}"

-- Pinned IDs, reserved identity, shadowing and the withheld declarations.
run_cmd Elab.Command.liftTermElabM do
  let pinned ← standards
  let source ← parse (include_str "Fixtures/SlicesSource.tla")
  let checked ← resolveFixture source
  let some sequences := checked.registry.moduleAt Sequences.sequencesId
    | throwError "missing pinned Sequences"
  let expected : List (Nat × Resolution.Name × Nat) := [(1, .ident "Seq", 1), (2, .ident "Len", 1),
    (concatUnit, .symbol .infix "\\o", 2), (4, .ident "Append", 2), (5, .ident "Head", 1),
    (6, .ident "Tail", 1), (subSeqUnit, .ident "SubSeq", 3), (8, .ident "SelectSeq", 2)]
  for (unit, name, arity) in expected do
    unless sequences.exports.any (fun b => b.id == .declared ⟨Sequences.sequencesId, [.unit unit]⟩ &&
        b.name == name && b.slots.length == arity) do
      throwError "unexpected pinned Sequences declaration at unit {unit}"
  unless lenUnit == 2 do throwError "unexpected Len unit"
  -- Sequences' LOCAL INSTANCE of Naturals exports nothing through Sequences.
  if sequences.exports.any (fun b => match b.id with
      | .declared site => site.moduleId != Sequences.sequencesId | _ => true) then
    throwError "a LOCAL INSTANCE declaration is visible through Sequences"
  let .function _ site _ _ _ (.ite _ _ _) ← lower checked "Joined" >>= fun
      | .eq _ left _ => pure left | other => pure other
    | throwError "unexpected \\o term"
  unless site == bodySite concatUnit do throwError "\\o did not expand its own body"
  let .error ⟨_, .duplicateModuleId _⟩ := resolve pinned
      [(root, .parsed source imports), (Sequences.sequencesId, .signature "Sequences" [] [])] root
    | throwError "caller input replaced the reserved Sequences module"
  -- A redeclaration at top level or in a LET conflicts with the pinned origin.
  for (text, unit) in [("SubSeq(s, m, n) == s\n", subSeqUnit),
      ("Probe == LET a \\o b == a IN <<1>> \\o <<2>>\n", concatUnit)] do
    let shadow ← parse ("---- MODULE Shadow ----\nEXTENDS Naturals, Sequences\n" ++ text ++ "====")
    match resolve pinned [(root, .parsed shadow imports)] root with
    | .error ⟨_, .conflictingName _ origin⟩ =>
      unless origin == .declared ⟨Sequences.sequencesId, [.unit unit]⟩ do
        throwError "redeclaration conflicted with {reprStr origin}"
    | _ => throwError "a redeclaration of pinned unit {unit} resolved"
  -- Withheld Sequences declarations and unadmitted Naturals stubs have no denotation.
  let withheld ← parse ("---- MODULE Withheld ----\nEXTENDS Naturals, Sequences\n" ++
    "X == Seq({1})\nA == Append(<<1>>, 2)\nH == Head(<<1>>)\nT == Tail(<<1>>)\n" ++
    "SS == SelectSeq(<<1>>, LAMBDA e : TRUE)\nM == SubSeq(<<1>>, 2 * 1, 3)\n====")
  let withheldChecked ← resolveFixture withheld
  for (unit, target) in [(0, 1), (1, 4), (2, 5), (3, 6), (4, 8)] do
    expectLowering withheldChecked unit (.declared ⟨Sequences.sequencesId, [.unit target]⟩)
  expectLowering withheldChecked 5 (.declared ⟨Sequences.naturalsId, [.unit 3]⟩)
  logInfo "Pinned Sequences IDs, body expansion, reserved identity, shadowing and withheld declarations passed"

end

private def joined : Expr := by_elab emit "Joined"
private def emptyLeft : Expr := by_elab emit "EmptyLeft"
private def emptyRight : Expr := by_elab emit "EmptyRight"
private def grouped : Expr := by_elab emit "Grouped"
private def middle : Expr := by_elab emit "Middle"
private def whole : Expr := by_elab emit "Whole"
private def single : Expr := by_elab emit "Single"
private def emptyFirst : Expr := by_elab emit "EmptyFirst"
private def emptyLast : Expr := by_elab emit "EmptyLast"
private def crossed : Expr := by_elab emit "Crossed"
private def adjacent : Expr := by_elab emit "Adjacent"
private def spanning : Expr := by_elab emit "Spanning"
private def emptyNonSequence : Expr := by_elab emit "EmptyNonSequence"
private def belowDomain : Expr := by_elab emit "BelowDomain"
private def aboveDomain : Expr := by_elab emit "AboveDomain"
private def nonSequence : Expr := by_elab emit "NonSequence"
private def stateSplit : Expr := by_elab emit "StateSplit"
private def decoyJoined : Expr := by_elab emitDecoy "Joined"
private def decoySliced : Expr := by_elab emitDecoy "Sliced"

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (valuation : Valuation Value.{u})

private noncomputable abbrev int (n : Int) : Value.{u} := .integer n

private noncomputable def ints (ns : List Int) : Value.{u} := .tuple (ns.map int)

private noncomputable abbrev E (term : Expr) : Value.{u} :=
  eval policy collection valuation term (fun _ => .set .empty)

private theorem denotes_numeral (n : Nat) :
    Denotes policy collection valuation (.numeral n) (int n) := fun _ => rfl

private theorem denotes_ints (ns : List Nat) :
    Denotes policy collection valuation (.tuple rfl (ns.map .numeral)) (ints (ns.map Int.ofNat)) :=
  fun _ => by
    change Value.tuple (Term.evalList _ _ _ _ _ _ _) = _
    unfold ints
    congr 1
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.map_cons, Term.evalList, ih]; rfl

private theorem denotes_of_eq {term : Expr} {v v' : Value.{u}}
    (h : Denotes policy collection valuation term v) (e : v = v') :
    Denotes policy collection valuation term v' := e ▸ h

private theorem eval_eq {left right : Expr} {l r : Value.{u}}
    (hl : Denotes policy collection valuation left l) (hr : Denotes policy collection valuation right r)
    (w : Nat → Value.{u}) :
    eval policy collection valuation (.eq false left right) w = Value.ofProp (l = r) := by
  change policy.booleans.ofProp (eval policy collection valuation left w =
    eval policy collection valuation right w) = _
  rw [hl, hr, Tagged.Policy.ofProp_eq]

private theorem ofProp_true {p : Prop} (h : p) : Value.ofProp.{u} p = .boolean true := by
  simp [Value.ofProp, h]

/-! ### Concatenation -/

private theorem denotes_s : Denotes policy collection valuation
    (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) (ints [10, 20, 30]) :=
  denotes_ints policy collection valuation [10, 20, 30]

private theorem denotes_t : Denotes policy collection valuation
    (.tuple rfl [.numeral 40, .numeral 50]) (ints [40, 50]) :=
  denotes_ints policy collection valuation [40, 50]

/-- `S \o T = <<10, 20, 30, 40, 50>>`, `<< >> \o T = T`, `S \o << >> = S` and
`(S \o T) \o <<60>> = S \o (T \o <<60>>)`. -/
private theorem parsed_concat :
    E policy collection valuation joined = .boolean true ∧
    E policy collection valuation emptyLeft = .boolean true ∧
    E policy collection valuation emptyRight = .boolean true ∧
    E policy collection valuation grouped = .boolean true := by
  have s := denotes_s policy collection valuation
  have t := denotes_t policy collection valuation
  have e := denotes_ints policy collection valuation []
  have sixty := denotes_ints policy collection valuation [60]
  have st := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b) (c := c)
    (d := d) policy collection valuation s s s s t t
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation st (denotes_ints policy collection valuation
      [10, 20, 30, 40, 50]) _).trans (ofProp_true rfl)
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation e e e e t t) t _).trans (ofProp_true rfl)
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation s s s s e e) s _).trans (ofProp_true rfl)
  · have t60 := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b)
      (c := c) (d := d) policy collection valuation t t t t sixty sixty
    exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation st st st st sixty sixty)
      (denotes_concatTerm_tuple policy collection valuation s s s s t60 t60) _).trans
      (ofProp_true rfl)

/-! ### SubSeq -/

private theorem slice {ns : List Int} {m n : Int} {result : List Int} (lo : 1 ≤ m)
    (hi : n ≤ ns.length) (ordered : m ≤ n + 1)
    (h : (ns.drop (m - 1).toNat).take (n + 1 - m).toNat = result) :
    Value.subSeq policy.numeric (ints.{u} ns) m n = ints result := by
  rw [ints, Value.subSeq_tuple _ _ lo (by simpa using hi) ordered, ← h]
  simp [ints, List.map_drop, List.map_take]

private theorem denotes_subSeq_s {key : Nat} {m n : Nat} {m₁ n' m₂ : Expr}
    (h₁ : m₁ = .numeral m) (h₂ : n' = .numeral n) (h₃ : m₂ = .numeral m) :
    Denotes policy collection valuation
      (subSeqTerm key (.tuple rfl [.numeral 10, .numeral 20, .numeral 30]) m₁ n' m₂)
      (Value.subSeq policy.numeric (ints [10, 20, 30]) m n) := by
  subst h₁ h₂ h₃
  exact denotes_subSeqTerm policy collection valuation (denotes_s policy collection valuation)
    (denotes_numeral policy collection valuation m) (denotes_numeral policy collection valuation n)
    (denotes_numeral policy collection valuation m)

/-- `SubSeq(S, 2, 3) = <<20, 30>>`, `SubSeq(S, 1, 3) = S` and `SubSeq(S, 2, 2) = <<20>>`. -/
private theorem parsed_slices :
    E policy collection valuation middle = .boolean true ∧
    E policy collection valuation whole = .boolean true ∧
    E policy collection valuation single = .boolean true := by
  refine ⟨?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_ints policy collection valuation [20, 30]) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_s policy collection valuation) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      (denotes_ints policy collection valuation [20]) _).trans
      (ofProp_true (slice policy (by omega) (by simp) (by omega) rfl))

/-- `SubSeq(S, 1, 0)`, `SubSeq(S, 4, 3)` and `SubSeq(S, 3, 1)` are `<< >>`, and so
is `SubSeq(TRUE, 2, 1)`: no position of the first operand is read. -/
private theorem parsed_empty :
    E policy collection valuation emptyFirst = .boolean true ∧
    E policy collection valuation emptyLast = .boolean true ∧
    E policy collection valuation crossed = .boolean true ∧
    E policy collection valuation emptyNonSequence = .boolean true := by
  have e := denotes_ints policy collection valuation []
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation (denotes_subSeq_s policy collection valuation rfl rfl rfl)
      e _).trans (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))
  · exact (eval_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation (v := .boolean true) (fun _ => rfl)
        (denotes_numeral policy collection valuation 2) (denotes_numeral policy collection valuation 1)
        (denotes_numeral policy collection valuation 2)) e _).trans
      (ofProp_true (Value.subSeq_of_lt _ _ (by omega)))

/-- `SubSeq(S, 1, 1) \o SubSeq(S, 2, 3) = S` and `SubSeq(S \o T, 3, 4) = <<30, 40>>`. -/
private theorem parsed_composed :
    E policy collection valuation adjacent = .boolean true ∧
    E policy collection valuation spanning = .boolean true := by
  have s := denotes_s policy collection valuation
  have t := denotes_t policy collection valuation
  have first := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeq_s policy collection valuation (key := key) (m := 1) (n := 1) rfl rfl rfl)
    (slice policy (result := [10]) (by omega) (by simp) (by omega) rfl)
  have rest := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeq_s policy collection valuation (key := key) (m := 2) (n := 3) rfl rfl rfl)
    (slice policy (result := [20, 30]) (by omega) (by simp) (by omega) rfl)
  refine ⟨?_, ?_⟩
  · exact (eval_eq policy collection valuation
      (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) s _).trans
      (ofProp_true (by simp [ints]))
  · have st := fun {key a b c d : Nat} => denotes_concatTerm_tuple (key := key) (a := a) (b := b)
      (c := c) (d := d) policy collection valuation s s s s t t
    exact (eval_eq policy collection valuation
      (denotes_subSeqTerm policy collection valuation st (denotes_numeral policy collection valuation 3)
        (denotes_numeral policy collection valuation 4) (denotes_numeral policy collection valuation 3))
      (denotes_ints policy collection valuation [30, 40]) _).trans
      (ofProp_true (slice policy (ns := [10, 20, 30, 40, 50]) (by omega) (by simp) (by omega) rfl))

/-! ### Out-of-domain operands -/

/-- `SubSeq(S, 0, 1)` and `SubSeq(S, 3, 4)` keep the reference length and read
`S[0]` and `S[4]` through the fixed application policy. -/
private theorem parsed_out_of_domain (outer : Unspecified.{u}) :
    E policy collection valuation belowDomain = Value.subSeq policy.numeric (ints [10, 20, 30]) 0 1 ∧
    Value.apply outer (E policy collection valuation belowDomain) (int 1) =
      policy.numeric .apply [ints [10, 20, 30], int 0] ∧
    Value.apply outer (E policy collection valuation belowDomain) (int 2) = int 10 ∧
    E policy collection valuation aboveDomain = Value.subSeq policy.numeric (ints [10, 20, 30]) 3 4 ∧
    Value.apply outer (E policy collection valuation aboveDomain) (int 1) = int 30 ∧
    Value.apply outer (E policy collection valuation aboveDomain) (int 2) =
      policy.numeric .apply [ints [10, 20, 30], int 4] := by
  have below := denotes_subSeq_s policy collection valuation (key := 0) (m := 0) (n := 1) rfl rfl rfl
  have above := denotes_subSeq_s policy collection valuation (key := 0) (m := 3) (n := 4) rfl rfl rfl
  change Denotes policy collection valuation belowDomain _ at below
  change Denotes policy collection valuation aboveDomain _ at above
  have lookup {i : Int} (lo : 1 ≤ i) (hi : i ≤ 3) :
      Value.apply policy.numeric (ints [10, 20, 30]) (int i) = ([10, 20, 30].map int)[(i - 1).toNat]'(by
        simp; omega) :=
    Value.apply_tuple_of_mem _ _ lo (by simpa using hi)
  have hb : E policy collection valuation belowDomain =
      Value.subSeq policy.numeric (ints [10, 20, 30]) 0 1 := below _
  have ha : E policy collection valuation aboveDomain =
      Value.subSeq policy.numeric (ints [10, 20, 30]) 3 4 := above _
  refine ⟨hb, ?_, ?_, ha, ?_, ?_⟩
  · rw [hb, ints, Value.apply_subSeq_outside _ _ _ (i := 1) (by omega) (by omega) (by simp)]
    rfl
  · rw [hb, Value.apply_subSeq _ _ _ (by omega) (by omega)]
    exact lookup (i := 1) (by omega) (by omega)
  · rw [ha, Value.apply_subSeq _ _ _ (by omega) (by omega)]
    exact lookup (i := 3) (by omega) (by omega)
  · rw [ha, ints, Value.apply_subSeq_outside _ _ _ (i := 2) (by omega) (by omega) (by simp)]
    rfl

/-- An expanded `s \o t` whose constructor bound is not a set reaches the
fixed collection policy with that bound. -/
private theorem eval_concatTerm_invalid {key a b c d : Nat} {s₁ t₁ s₂ s₃ t₂ s₄ : Expr} {s t : Value.{u}}
    (h₁ : Denotes policy collection valuation s₁ s) (k₁ : Denotes policy collection valuation t₁ t)
    (invalid : (Value.interval policy.numeric (int 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t))).asSet =
        none) (w : Nat → Value.{u}) :
    eval policy collection valuation (concatTerm key a b c d s₁ t₁ s₂ s₃ t₂ s₄) w =
      collection (.function (Value.interval policy.numeric (int 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)))) := by
  have bound : eval policy collection valuation
      (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w =
      Value.interval policy.numeric (int 1) (Value.add policy.numeric
        (Value.lenChoice policy.numeric policy.choice s) (Value.lenChoice policy.numeric policy.choice t)) := by
    rw [intervalTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.interval_apply]
    rw [plusTerm, eval_numeric]
    simp only [List.map_cons, List.map_nil, Tagged.Policy.add_apply,
      eval_lenTerm policy collection valuation a h₁, eval_lenTerm policy collection valuation b k₁]
    rfl
  change (policy.collectionOperations collection).function
    (eval policy collection valuation (intervalTerm (.numeral 1) (plusTerm (lenTerm a s₁) (lenTerm b t₁))) w)
    _ = _
  rw [bound]
  simp [Tagged.Policy.collectionOperations, invalid]

/-- `S \o TRUE`: with policies whose results on `TRUE` are not sets or integers,
`Len(TRUE)` is the no-witness choice and the constructor bound reaches the
fixed collection policy. -/
private theorem parsed_nonsequence
    (hd : (policy.numeric .domain [.boolean true]).asSet = none)
    (ha : (policy.numeric .add [int 3, policy.choice.noWitness]).asInt = none)
    (hn : policy.choice.noWitness.asInt = none)
    (hi : (policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]]).asSet =
      none) :
    E policy collection valuation nonSequence = collection (.function
      (policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]])) := by
  have lenTrue : Value.lenChoice policy.numeric policy.choice (.boolean true) = policy.choice.noWitness :=
    Value.lenChoice_of_no_length _ _ fun n h => by
      rw [Value.domain_nonfunction _ (Value.asFunction_boolean true), Value.interval_integer] at h
      simp [h] at hd
  have lenS : Value.lenChoice policy.numeric policy.choice (ints [10, 20, 30]) = int 3 :=
    Value.lenChoice_tuple _ _ _
  have value : Value.interval policy.numeric (int 1) (Value.add policy.numeric
      (Value.lenChoice policy.numeric policy.choice (ints [10, 20, 30]))
      (Value.lenChoice policy.numeric policy.choice (.boolean true))) =
      policy.numeric .interval [int 1, policy.numeric .add [int 3, policy.choice.noWitness]] := by
    rw [lenS, lenTrue]
    simp [Value.add, Value.interval, hn, ha]
  rw [← value]
  exact eval_concatTerm_invalid policy collection valuation (denotes_s policy collection valuation)
    (fun _ => rfl) (value ▸ hi) _

/-! ### A state-level split -/

private def xId : BindingId := .declared ⟨"fixture/SlicesSource", [.unit 18, .member 0]⟩

/-- `SubSeq(x, 1, 1) \o SubSeq(x, 2, Len(x)) = x` in every state whose `x` is a
nonempty sequence. -/
private theorem parsed_state_split (xs : List Value.{u}) (nonempty : xs ≠ [])
    (state : valuation.flexible xId = .tuple xs) :
    E policy collection valuation stateSplit = .boolean true := by
  have x : Denotes policy collection valuation (.flexible xId) (.tuple xs) := fun _ => state
  have len : Denotes policy collection valuation (lenTerm 0 (.flexible xId)) (.integer xs.length) :=
    fun w => (eval_lenTerm policy collection valuation 0 x w).trans (Value.lenChoice_tuple _ _ _)
  have one : 1 ≤ xs.length := List.length_pos_iff.mpr nonempty
  have first := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x (denotes_numeral policy collection valuation 1)
      (denotes_numeral policy collection valuation 1) (denotes_numeral policy collection valuation 1))
    (Value.subSeq_prefix _ xs one)
  have rest := fun {key} => denotes_of_eq policy collection valuation
    (denotes_subSeqTerm policy collection valuation (key := key) x
      (denotes_numeral policy collection valuation 2) len (denotes_numeral policy collection valuation 2))
    (Value.subSeq_suffix _ xs one)
  exact (eval_eq policy collection valuation
    (denotes_concatTerm_tuple policy collection valuation first first first first rest rest) x _).trans
    (ofProp_true (by rw [List.take_append_drop]))

/-! ### Wrong origin -/

private theorem wrong_origin :
    E policy collection valuation decoyJoined = .integer 5 ∧
    E policy collection valuation decoySliced = .integer 7 := ⟨rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``parsed_concat, ``parsed_slices, ``parsed_empty, ``parsed_composed,
    ``parsed_out_of_domain, ``parsed_nonsequence, ``parsed_state_split, ``wrong_origin,
    ``eval_lenTerm, ``eval_concatTerm, ``denotes_concatTerm_tuple, ``eval_subSeqTerm,
    ``denotes_subSeqTerm, ``Value.lenChoice_tuple, ``Value.lenChoice_of_no_length,
    ``Value.concatBody_tuple, ``Value.subSeq_of_lt, ``Value.apply_subSeq, ``Value.apply_subSeq_outside,
    ``Value.subSeq_tuple, ``Value.subSeq_prefix, ``Value.subSeq_suffix, ``Value.subSeq_whole,
    ``Value.concatBody_subSeq_adjacent]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo "Sequences \\o and SubSeq source equations, reusable laws and transitive axiom audit passed"

end Silmaril.Logic.Temporal.TLA.DataElab.SequenceSlicesSource
