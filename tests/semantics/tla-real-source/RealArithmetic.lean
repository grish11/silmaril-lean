module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms
public import Lean
public meta import Lean
meta import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
meta import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

namespace Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealArithmetic

open DataElab DataElab.Tagged DataElab.RealSource Data.Tagged Resolution

private abbrev RealTerm := DataElab.Term RealSource.signature
private meta abbrev root : ModuleId := "fixture/RealArithmetic"
private meta abbrev unitId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.unit i]⟩
private meta abbrev memberId (id : ModuleId) (i : Nat) : BindingId := .declared ⟨id, [.member i]⟩
private meta abbrev realImports : ImportMap := [("Reals", realsId)]

meta section

open Lean
open Elab.Term (TermElabM)

deriving instance ToExpr for Resolution.Fixity
deriving instance ToExpr for Resolution.Name
deriving instance ToExpr for Step
deriving instance ToExpr for Site
deriving instance ToExpr for BindingId

private def parse (text : String) : TermElabM Surface.Module :=
  ofExcept ((Surface.Parser.parseModule text).mapError reprStr)

private def readPinned (directory : System.FilePath) (name : String) : TermElabM Surface.Module := do
  let source ← parse (← IO.FS.readFile (directory / (name ++ ".tla")))
  unless source.name == name do throwError "expected standard module {name}"
  return source

private def resolveGraph (source : Surface.Module) (imports : ImportMap) (libraries : Registry) :
    TermElabM CheckedRegistry :=
  ofExcept ((resolveWith .core ((root, .parsed source imports) :: libraries) root).mapError reprStr)

private def checkedModule (registry : CheckedRegistry) (id : ModuleId) : TermElabM CheckedModule :=
  match registry.moduleAt id with
  | some checked => pure checked
  | none => throwError "missing module {id}"

private def fixture : TermElabM Surface.Module := do
  parse (← IO.FS.readFile "tests/semantics/tla-real-source/RealArithmetic.tla")

private def requireReference (registry : CheckedRegistry) (path : Path) (expected : BindingId) :
    TermElabM Unit := do
  let checked ← checkedModule registry root
  unless checked.referenceAt path == some ⟨expected, .application⟩ do
    throwError "unexpected reference at {reprStr path}: {reprStr (checked.referenceAt path)}"

/-- Each ordered-field operator resolves to its originating Naturals or Integers declaration. -/
private def requireUses (registry : CheckedRegistry) (declaration : ModuleId → Nat → BindingId) :
    TermElabM Unit := do
  let naturals := declaration IntegerSource.naturalsId
  requireReference registry [.unit 2, .body] (naturals 1)
  requireReference registry [.unit 3, .body, .operand 0] (naturals 2)
  requireReference registry [.unit 4, .body, .operand 0] (declaration IntegerSource.integersId 1)
  requireReference registry [.unit 6, .body] (naturals 3)
  requireReference registry [.unit 8, .body] (naturals 5)
  requireReference registry [.unit 11, .body] (naturals 6)
  requireReference registry [.unit 10, .body] (naturals 7)
  requireReference registry [.unit 12, .body] (naturals 8)
  requireReference registry [.unit 19, .body] (naturals 4)
  requireReference registry [.unit 20, .body] (naturals 11)

/-- The attested members that the real profile routes to ordered-field operations. -/
private def lifted : List (ModuleId × Nat × RealPrimitive) :=
  [(IntegerSource.naturalsId, 1, .add), (IntegerSource.naturalsId, 2, .sub),
    (IntegerSource.naturalsId, 3, .mul), (IntegerSource.naturalsId, 5, .lt),
    (IntegerSource.naturalsId, 6, .gt), (IntegerSource.naturalsId, 7, .le),
    (IntegerSource.naturalsId, 8, .ge), (IntegerSource.integersId, 1, .neg)]

-- Compare the complete resolved pinned modules with the signature projection,
-- and check the interpretation table at every attested identity.
run_cmd Elab.Command.liftTermElabM do
  let some directory ← IO.getEnv "SILMARIL_TLA_REAL_FIXTURES"
    | throwError "stage the pinned sources with tla-real-source/check.py"
  unless (← IO.getEnv "SILMARIL_TLA_REAL_REVISION") == some IntegerSource.revision do
    throwError "unexpected TLA+ revision"
  let naturals ← readPinned directory "Naturals"
  let integers ← readPinned directory "Integers"
  let reals ← readPinned directory "Reals"
  let source ← fixture
  let full ← resolveGraph source realImports
    [(IntegerSource.naturalsId, .parsed naturals []),
      (IntegerSource.integersId, .parsed integers [("Naturals", IntegerSource.naturalsId)]),
      (realsId, .parsed reals [("Integers", IntegerSource.integersId)])]
  let projected ← resolveGraph source realImports RealSource.inputs
  for (id, operators) in IntegerSource.members do
    let original ← checkedModule full id
    let view ← checkedModule projected id
    unless original.source.map (·.units.length) == some operators.length &&
        view.source.isNone && original.imports == view.imports &&
        original.exports.length == view.exports.length do
      throwError "unexpected source units, imports or exports for {id}"
    for ((name, op), index) in operators.zipIdx do
      let slots := List.replicate op.arity Slot.expression
      unless original.bindingAt name == some ⟨unitId id index, name.canonical, .operator, slots, false⟩ &&
          view.bindingAt name == some ⟨memberId id index, name.canonical, .operator, slots, false⟩ do
        throwError "unexpected declaration identity or shape for {reprStr name} in {id}"
      let expected : Operator := match lifted.find? (fun (m, i, _) => m == id && i == index) with
        | some (_, _, real) => .inr real
        | none => .inl op
      unless RealSource.operatorAt (memberId id index) == some expected &&
          IntegerSource.operatorAt (memberId id index) == some op &&
          (RealSource.operatorAt (unitId id index)).isNone do
        throwError "unexpected interpretation for {reprStr name} in {id}"
  unless lifted.all fun (id, index, _) => (IntegerSource.members.lookup id).any (index < ·.length) do
    throwError "lifted member outside the attested signatures"
  requireUses full unitId
  requireUses projected memberId
  let levels ← ofExcept ((Levels.check projected (RealSource.levels projected)).mapError reprStr)
  for index in List.range 21 do
    unless (levels.operatorAt (unitId root index)).map (·.result.floor) == some .constant do
      throwError "unexpected level for unit {index}"
  logInfo "Pinned declarations, real interpretation table, resolver uses and constant levels checked"

-- A same-named Naturals signature under a foreign ID lacks an interpretation.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE ForeignClient ----
EXTENDS Naturals
Sum == 1 + 2
====
"
  let foreignId : ModuleId := "foreign/Naturals"
  let some naturals := RealSource.inputs.lookup IntegerSource.naturalsId
    | throwError "missing Naturals signature"
  let registry ← resolveGraph source [("Naturals", foreignId)] [(foreignId, naturals)]
  let id := memberId foreignId 1
  requireReference registry [.unit 0, .body] id
  match RealSource.lowerState registry 32 (unitId root 0) with
  | .error (.levels ⟨⟨home, _⟩, .missingExternalSignature _⟩) =>
    unless home == foreignId do throwError "wrong level diagnostic"
  | result => throwError "expected foreign levels to be rejected, got {reprStr (result.map (fun _ => ()))}"
  match lowerDefinition registry RealSource.signature 32 (unitId root 0) with
  | .error ⟨⟨home, path⟩, .missingPrimitive rejected⟩ =>
    unless home == root && path == [.unit 0, .body] && rejected == id do
      throwError "wrong missing-primitive diagnostic"
  | result => throwError "expected an unadmitted foreign declaration, got {reprStr (result.map (·.term))}"
  logInfo "Foreign same-named + rejected by levels and at its exact call site"

-- The integer profile keeps rejecting real operands written as decimals.
run_cmd Elab.Command.liftTermElabM do
  let source ← parse r"
---- MODULE IntegerOnly ----
EXTENDS Integers
MixedSum == 0.5 + 1
====
"
  let registry ← resolveGraph source [("Integers", IntegerSource.integersId)] IntegerSource.inputs
  match IntegerSource.lowerState registry 32 (unitId root 0) with
  | .error (.lowering ⟨⟨home, path⟩, .unsupported .literal⟩) =>
    unless home == root && path == [.unit 0, .body, .operand 0] do
      throwError "wrong literal diagnostic site"
  | _ => throwError "expected the integer profile to reject a decimal operand"
  logInfo "Integer profile rejects a decimal operand of +"

-- Quote the actual lowered term for kernel-checked equations.
private partial def quoteTerm (term : RealTerm) : TermElabM Lean.Expr := do
  let sig := mkConst ``RealSource.signature
  let core := mkConst ``Fragment.core
  let node := fun ctor args => mkAppN (mkApp2 (mkConst ctor) sig core) args
  match term with
  | .numeral n => return node ``DataElab.Term.numeral #[toExpr n]
  | .boolean b => return node ``DataElab.Term.boolean #[toExpr b]
  | .eq negated l r => return node ``DataElab.Term.eq #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .mem negated l r => return node ``DataElab.Term.mem #[toExpr negated, ← quoteTerm l, ← quoteTerm r]
  | .enum values =>
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig core) (← values.mapM quoteTerm)
    return node ``DataElab.Term.enum #[values]
  | .external id arity _ args =>
    let .declared site := id | throwError "unexpected external identity {reprStr id}"
    let moduleId ←
      if site.moduleId == IntegerSource.naturalsId then pure (mkConst ``IntegerSource.naturalsId)
      else if site.moduleId == IntegerSource.integersId then pure (mkConst ``IntegerSource.integersId)
      else if site.moduleId == realsId then pure (mkConst ``realsId)
      else throwError "unexpected external module {site.moduleId}"
    let key := mkApp (mkConst ``BindingId.declared)
      (mkApp2 (mkConst ``Site.mk) moduleId (toExpr site.path))
    let admitted ← Meta.mkEq (mkApp sig key) (toExpr (some arity))
    let proof ← Elab.Term.elabTerm (← `(by decide)) (some admitted)
    let values ← Meta.mkListLit (mkApp2 (mkConst ``DataElab.Term) sig core) (← args.mapM quoteTerm)
    return node ``DataElab.Term.external #[key, toExpr arity, proof, values]
  | _ => throwError "unexpected real term {reprStr term}"

private def emitReal (index : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← fixture) realImports RealSource.inputs
  quoteTerm (← ofExcept ((RealSource.lowerState registry 32 (unitId root index)).mapError reprStr)).term

private def lookalike : TermElabM Surface.Module := parse r"
---- MODULE Lookalike ----
a + b == 42
a < b == FALSE
Sum == 0.5 + 0.5
Less == 0.5 < 1
====
"

/-- Local operators expand their own bodies, never the standard interpretation. -/
private def emitLookalike (index declaration : Nat) : TermElabM Lean.Expr := do
  let registry ← resolveGraph (← lookalike) [] []
  let id := unitId root declaration
  requireReference registry [.unit index, .body] id
  unless RealSource.operatorAt id == none do throwError "local body received a standard interpretation"
  quoteTerm (← ofExcept ((RealSource.lowerState registry 32 (unitId root index)).mapError reprStr)).term

end

private noncomputable def eval (policy : Policy.{0}) (valuation : Valuation Value.{0})
    (term : RealTerm) : Value.{0} :=
  term.eval policy.operations policy.booleans (external policy) valuation (fun _ => Value.set .empty)

private theorem integer_nat (n : Nat) : Value.integer.{0} (Int.ofNat n) = Value.real (n : ℝ) := by
  rw [← Value.real_intCast]
  simp

private theorem ofProp_of {p : Prop} (h : p) : Value.ofProp.{0} p = Value.boolean true := by
  simp [Value.ofProp, h]

private theorem ofProp_of_not {p : Prop} (h : ¬ p) : Value.ofProp.{0} p = Value.boolean false := by
  simp [Value.ofProp, h]

variable (policy : Policy.{0}) (valuation : Valuation Value.{0})

/-- Unfold the lowered term to the tagged real operations on real numerals. -/
macro "simpReal" : tactic =>
  `(tactic| simp (disch := norm_num) only [eval, DataElab.Term.eval, DataElab.Term.evalList,
    Policy.numeral_eq, Bool.false_eq_true, ite_false, Policy.ofProp_eq, Policy.mem_value,
    external_real_apply _ (id := memberId realsId 1) (op := .div) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 1) (op := .add) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 2) (op := .sub) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 3) (op := .mul) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 5) (op := .lt) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 6) (op := .gt) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 7) (op := .le) rfl,
    external_real_apply _ (id := memberId IntegerSource.naturalsId 8) (op := .ge) rfl,
    external_real_apply _ (id := memberId IntegerSource.integersId 1) (op := .neg) rfl,
    external_integer_apply _ (id := memberId IntegerSource.integersId 0) (op := .integers) rfl,
    external_integer_apply _ (id := memberId IntegerSource.naturalsId 4) (op := .pow) rfl,
    external_integer_apply _ (id := memberId IntegerSource.naturalsId 11) (op := .interval) rfl,
    div_apply, add_apply, sub_apply, mul_apply, neg_apply, le_apply, ge_apply, lt_apply,
    gt_apply, Policy.integers_apply, Policy.pow_apply, Policy.interval_apply, integer_nat,
    Value.div_real, Value.realAdd_real, Value.realSub_real, Value.realMul_real,
    Value.realNeg_real, Value.realLe_real, Value.realLt_real, Value.real_injective.eq_iff,
    Nat.cast_ofNat])

/-- Non-integral operands: `1.5 + 2.25 = 3.75`. -/
theorem parsed_sum : eval policy valuation (by_elab emitReal 0) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- A mixed sum: `0.5 + 1 = 1.5`. -/
theorem parsed_mixed_sum : eval policy valuation (by_elab emitReal 1) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- An integral real sum is the tagged integer: `0.5 + 0.5` is `1`. -/
theorem parsed_integral_sum : eval policy valuation (by_elab emitReal 2) = Value.integer 1 := by
  simpReal
  rw [← Value.real_intCast]
  norm_num

theorem parsed_difference : eval policy valuation (by_elab emitReal 3) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

/-- `-. a == 0 - a` holds on a non-integral real. -/
theorem parsed_negation : eval policy valuation (by_elab emitReal 4) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

theorem parsed_product : eval policy valuation (by_elab emitReal 5) = Value.boolean true := by
  simpReal
  exact ofProp_of (by norm_num)

theorem parsed_mixed_product : eval policy valuation (by_elab emitReal 6) = Value.real (3 / 2) := by
  simpReal
  norm_num

/-- Integer conservativity on a parsed integer expression: `2 + 3 * 4 - 1` is `13`. -/
theorem parsed_integer_arithmetic :
    eval policy valuation (by_elab emitReal 7) = Value.integer 13 := by
  simpReal
  rw [← Value.real_intCast]
  norm_num

theorem parsed_order :
    eval policy valuation (by_elab emitReal 8) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 9) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 10) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 11) = Value.boolean true ∧
      eval policy valuation (by_elab emitReal 12) = Value.boolean false ∧
      eval policy valuation (by_elab emitReal 13) = Value.boolean true := by
  simpReal
  exact ⟨ofProp_of (by norm_num), ofProp_of_not (by norm_num), ofProp_of (by norm_num),
    ofProp_of (by norm_num), ofProp_of_not (by norm_num), ofProp_of (by norm_num)⟩

/-- `0.5 + 0.5 \in Int`: the integral sum is a member of `Int`. -/
theorem parsed_sum_in_int : eval policy valuation (by_elab emitReal 14) = Value.boolean true := by
  simpReal
  rw [show (5 / 10 + 5 / 10 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Value.real_intCast, Value.mem_set,
    SetData.mem_integers]
  exact ofProp_of ⟨1, rfl⟩

private theorem half_not_integral : ∀ n : ℤ, (n : ℝ) ≠ 5 / 10 := by
  intro n h
  have h2 : (2 * n : ℝ) = 1 := by rw [h]; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Wrong-kind operands reach the integer profile's fixed policy calls, with
the original operands. -/
theorem parsed_malformed :
    eval policy valuation (by_elab emitReal 15) =
        policy.numeric .add [Value.boolean true, Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 16) =
        policy.numeric .intNeg [Value.set (SetData.enum [])] ∧
      eval policy valuation (by_elab emitReal 17) =
        policy.numeric .le [Value.set (SetData.enum []), Value.real (5 / 10)] ∧
      eval policy valuation (by_elab emitReal 18) = Value.boolean true := by
  simpReal
  refine ⟨Value.realAdd_bad_left _ (Value.asReal_boolean _),
    Value.realNeg_bad _ (Value.asReal_set _),
    Value.realLe_bad_left _ (Value.asReal_set _) (Value.real_ne_set _ _).symm,
    Value.realLe_self _ _⟩

/-- Real exponentiation and intervals with a non-integral bound stay with the
integer contracts, so a non-integral operand reaches their fixed policies. -/
theorem parsed_integer_contracts :
    eval policy valuation (by_elab emitReal 19) =
        policy.numeric .pow [Value.real (5 / 10), Value.integer 2] ∧
      eval policy valuation (by_elab emitReal 20) =
        policy.numeric .interval [Value.real (5 / 10), Value.integer 2] := by
  simpReal
  have h := Value.asInt_real_of_not_integral.{0} half_not_integral
  have two : Value.real.{0} 2 = Value.integer 2 := by
    rw [← Value.real_intCast]
    norm_num
  rw [two]
  exact ⟨by rw [Value.pow, h], by rw [Value.interval, h]⟩

/-- Local `+` and `<` expand their own bodies, not the standard interpretation. -/
theorem parsed_lookalike :
    eval policy valuation (by_elab emitLookalike 2 0) = Value.integer 42 ∧
      eval policy valuation (by_elab emitLookalike 3 1) = Value.boolean false :=
  ⟨rfl, rfl⟩

open Lean in
run_cmd do
  let declarations := [``RealSource.lowerState, ``RealSource.external,
    ``RealSource.external_conservative, ``RealSource.operatorAt_of_integer,
    ``Value.realAdd_real, ``Value.realSub_real, ``Value.realMul_real, ``Value.realNeg_real,
    ``Value.realLe_real, ``Value.realLt_real, ``Value.realAdd_real_integer,
    ``Value.realMul_integer_real, ``Value.realLt_integer_real, ``Value.realLe_real_integer,
    ``Value.realAdd_eq_add, ``Value.realSub_eq_sub, ``Value.realMul_eq_mul,
    ``Value.realLe_eq_le, ``Value.realLt_eq_lt, ``Value.realNeg_eq_intNeg,
    ``Value.realAdd_integer, ``Value.realSub_integer, ``Value.realMul_integer,
    ``Value.realNeg_integer, ``Value.realLe_integer, ``Value.realLt_integer,
    ``Value.realLe_self, ``Value.realAdd_bad_left, ``Value.realAdd_bad_right,
    ``Value.realLe_bad_left, ``Value.realNeg_bad,
    ``parsed_sum, ``parsed_mixed_sum, ``parsed_integral_sum, ``parsed_difference,
    ``parsed_negation, ``parsed_product, ``parsed_mixed_product, ``parsed_integer_arithmetic,
    ``parsed_order, ``parsed_sum_in_int, ``parsed_malformed, ``parsed_integer_contracts,
    ``parsed_lookalike]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Transitive axiom audit passed for {declarations.length} real arithmetic declarations"

end Silmaril.Logic.Temporal.TLA.SourceAcceptance.RealArithmetic
