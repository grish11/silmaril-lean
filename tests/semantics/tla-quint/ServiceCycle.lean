module

import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import all Silmaril.Logic.Temporal.TLA.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
import Silmaril.Logic.Temporal.TLA.Encoding.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Lean

open Silmaril.Logic.Temporal.TLA
open Silmaril.ProofFormats.TLA
open Elaborator (TemporalFormula)
open Surface (Expr ModuleUnit)

private def profile : Import.Profile := .quintApalache0624 [("phase", .int)]
private def source : String := include_str "ServiceCycle.tla"

private def ref (name : String) : Expr := .ref (.operator (.ident name)) [] []
private def bin (op : String) (left right : Expr) : Expr := .infix (.symbol op) left right
private def defn (name : String) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name []) body)

private def tree : Surface.Module :=
  let phase := ref "phase"
  let atPhase (n : Nat) := bin "=" phase (.literal (.natural n))
  let setPhase (n : Nat) := bin ":=" (.postfix .prime phase) (.literal (.natural n))
  let branch (n m : Nat) := bin "/\\" (atPhase n) (setPhase m)
  let step := bin "\\/" (bin "\\/" (bin "\\/" (branch 0 1) (branch 1 2))
    (bin "/\\" (bin "\\/" (atPhase 2) (atPhase 3)) (setPhase 1))) (ref "service")
  let safe := bin "/\\" (ref "atStart") (.prefix .always (.action .square (ref "step") phase))
  ⟨"ServiceCycle", ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"],
    [.variables ["phase"], defn "init" (atPhase 0), defn "service" (branch 1 3),
      defn "atStart" (atPhase 0), defn "step" step, defn "q_init" (ref "init"),
      defn "safe" safe, defn "q_step" (ref "step"),
      defn "weak" (bin "/\\" (ref "safe") (.fairness .weak phase (ref "service"))),
      defn "strong" (bin "/\\" (ref "safe") (.fairness .strong phase (ref "service")))]⟩

-- Match the entire parser result to the tree on which the kernel proofs operate.
#guard match Surface.Parser.parseModule source with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText tree
  | .error _ => false

#guard ["safe", "weak", "strong"].all fun name =>
  (Import.importTemporal profile.signature profile.libraries name source).isOk

private def checked := Elaborator.elaborate profile.libraries profile.signature tree
private def ρ := profile.signature.noRigid
private abbrev PhaseState := Kernel.State profile.signature.scope

private def state (phase : Int) : PhaseState
  | .int, _ => phase
  | .bool, _ => false

private def phaseOf (s : PhaseState) : Int := s .int ⟨"phase", rfl⟩

private def step : Kernel.StepPredicate profile.signature.scope :=
  (checked >>= (·.stepPredicate "q_step")).toOption.get (by decide)
private def service : Kernel.StepPredicate profile.signature.scope :=
  (checked >>= (·.stepPredicate "service")).toOption.get (by decide)
private def observe : Elaborator.Observation profile.signature.scope :=
  let phase := Kernel.Term.flex (Γ := profile.signature.scope) (a := .int) ⟨"phase", rfl⟩
  Kernel.Term.enumeration [Kernel.Term.map Sum.inl phase]

private def safe : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "safe")).toOption.get (by decide)
private def weak : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "weak")).toOption.get (by decide)
private def strong : TemporalFormula profile.signature.scope :=
  (checked >>= (·.temporalFormula "strong")).toOption.get (by decide)

-- Reference semantics from the Quint branches and the documented temporal operators.
private def edge (a b : Int) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3)

private def safeRef (run : Behavior Int) : Prop :=
  run 0 = 0 ∧ ∀ i, edge (run i) (run (i + 1)) ∨ run (i + 1) = run i

private def recurringService (run : Behavior Int) : Prop :=
  ∀ i, ∃ j, i ≤ j ∧ run j = 1 ∧ run (j + 1) = 3

private theorem step_iff (a b : Int) : (step.toAction ρ) (state a) (state b) ↔ edge a b := by
  change (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∨ ((a = 2 ∨ a = 3) ∧ b = 1)) ∨
    (a = 1 ∧ b = 3) ↔ edge a b
  simp only [edge, or_and_right, or_assoc]

private theorem visible_iff (s t : PhaseState) :
    (service.toAction ρ).angle (observe ρ) s t ↔ phaseOf s = 1 ∧ phaseOf t = 3 := by
  change (phaseOf s = 1 ∧ phaseOf t = 3) ∧
    [Sum.inl (β := Bool) (phaseOf t)] ≠ [.inl (phaseOf s)] ↔ _
  exact ⟨And.left, fun ⟨h, k⟩ => ⟨⟨h, k⟩, by simp [h, k]⟩⟩

private theorem enabled_iff (s : PhaseState) :
    ((service.toAction ρ).angle (observe ρ)).enabled s ↔ phaseOf s = 1 := by
  unfold Action.enabled
  simp only [visible_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨state 3, h, rfl⟩⟩

private theorem safe_iff (run : Behavior Int) :
    (safe.toFormula ρ).Sat (run.map state) ↔ safeRef run := by
  change (run 0 = 0 ∧
    ((TemporalFormula.alwaysBracket step observe).toFormula ρ).Sat (run.map state)) ↔ _
  rw [TemporalFormula.sat_alwaysBracket]
  simp only [safeRef, Behavior.map, step_iff]
  change (run 0 = 0 ∧ ∀ i, edge (run i) (run (i + 1)) ∨
    [Sum.inl (β := Bool) (run (i + 1))] = [.inl (run i)]) ↔ _
  simp only [List.cons.injEq, Sum.inl.injEq, and_true]

private theorem weak_iff (run : Behavior Int) :
    (weak.toFormula ρ).Sat (run.map state) ↔ safeRef run ∧
      ((∃ i, ∀ j, i ≤ j → run j = 1) → recurringService run) := by
  change (safe.toFormula ρ).Sat (run.map state) ∧
    ((TemporalFormula.weakFair service observe).toFormula ρ).Sat (run.map state) ↔ _
  rw [safe_iff, TemporalFormula.sat_weakFair]
  simp only [enabled_iff, visible_iff, recurringService, Behavior.map, phaseOf, state]

private theorem strong_iff (run : Behavior Int) :
    (strong.toFormula ρ).Sat (run.map state) ↔ safeRef run ∧
      ((∀ i, ∃ j, i ≤ j ∧ run j = 1) → recurringService run) := by
  change (safe.toFormula ρ).Sat (run.map state) ∧
    ((TemporalFormula.strongFair service observe).toFormula ρ).Sat (run.map state) ↔ _
  rw [safe_iff, TemporalFormula.sat_strongFair]
  simp only [enabled_iff, visible_iff, recurringService, Behavior.map, phaseOf, state]

-- One state of prefix followed by the two-state cycle (1, target), forever.
private def lasso (target : Int) : Behavior Int
  | 0 => 0
  | n + 1 => if n % 2 = 0 then 1 else target

private theorem lasso_safe (target : Int) (h : target = 2 ∨ target = 3) : safeRef (lasso target) := by
  refine ⟨rfl, fun i => Or.inl ?_⟩
  cases i with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ n =>
    rcases h with rfl | rfl <;>
      by_cases even : n % 2 = 0 <;>
      simp [edge, lasso, even, show (n + 1) % 2 = 0 ↔ ¬ n % 2 = 0 by omega]

private theorem lasso_pair (target : Int) (i : Nat) :
    lasso target (2 * i + 1) = 1 ∧ lasso target (2 * i + 2) = target := by
  have even : 2 * i % 2 = 0 := by omega
  simp [lasso, even]

private theorem service_lasso :
    (weak.toFormula ρ).Sat ((lasso 3).map state) ∧
    (strong.toFormula ρ).Sat ((lasso 3).map state) := by
  have occurs : recurringService (lasso 3) := fun i => ⟨2 * i + 1, by omega, lasso_pair 3 i⟩
  exact ⟨(weak_iff _).mpr ⟨lasso_safe 3 (Or.inr rfl), fun _ => occurs⟩,
    (strong_iff _).mpr ⟨lasso_safe 3 (Or.inr rfl), fun _ => occurs⟩⟩

private theorem bypass_lasso :
    (weak.toFormula ρ).Sat ((lasso 2).map state) ∧
    ¬ (strong.toFormula ρ).Sat ((lasso 2).map state) := by
  constructor
  · refine (weak_iff _).mpr ⟨lasso_safe 2 (Or.inl rfl), ?_⟩
    rintro ⟨i, alwaysReady⟩
    have := alwaysReady (2 * i + 2) (by omega)
    rw [(lasso_pair 2 i).2] at this
    omega
  · intro fair
    have ready : ∀ i, ∃ j, i ≤ j ∧ lasso 2 j = 1 :=
      fun i => ⟨2 * i + 1, by omega, (lasso_pair 2 i).1⟩
    obtain ⟨j, _, _, serviced⟩ := (strong_iff _).mp fair |>.2 ready 0
    simp [lasso] at serviced
    split at serviced <;> omega

/-! ## Behaviors of the imported formulas against a typed reference system

`Phase` is the reference state type and `Next` the reference relation, one
constructor per Quint branch. `enc` sends each phase to the kernel state with
that integer phase; integers outside `0..3` encode nothing. Only `phase` is
declared, so the observation `phase` determines the kernel state, and the
full-observation specialization `Agreement.sat_iff_full` applies to the
imported `safe`. The imported `service` action and its `WF`/`SF` clauses go
through `AngleAgreement`. -/

namespace ServiceCycleBehaviors

inductive Phase where
  | start
  | ready
  | bypass
  | served
  deriving DecidableEq

def Phase.code : Phase → Int
  | .start => 0
  | .ready => 1
  | .bypass => 2
  | .served => 3

/-- The reference steps, one per Quint branch. -/
inductive Next : Phase → Phase → Prop
  | begin : Next .start .ready
  | skip : Next .ready .bypass
  | rejoin : Next .bypass .ready
  | finish : Next .served .ready
  | serve : Next .ready .served

/-- The reference `service` action. -/
def Serve (s t : Phase) : Prop := s = .ready ∧ t = .served

private def enc (p : Phase) : PhaseState := state p.code

private def atStart : Kernel.StatePredicate profile.signature.scope :=
  (checked >>= (·.statePredicate "atStart")).toOption.get (by decide)

/-- `phase` is the only declared variable. -/
private theorem state_phaseOf (σ : PhaseState) : state (phaseOf σ) = σ := by
  funext a ⟨name, hname⟩
  have key := hname
  simp only [profile, Import.Profile.quintApalache0624, List.lookup] at key
  cases a <;> cases e : name == "phase" <;> simp only [e] at key <;>
    first
    | exact absurd key (by decide)
    | (obtain rfl := beq_iff_eq.mp e; rfl)

private theorem enc_injective : Function.Injective enc := by
  intro s t h
  have := congrArg phaseOf h
  cases s <;> cases t <;> first | rfl | exact absurd this (by decide)

private theorem observe_full ⦃σ τ : PhaseState⦄ (h : observe ρ σ = observe ρ τ) : σ = τ := by
  change [Sum.inl (β := Bool) (phaseOf σ)] = [.inl (phaseOf τ)] at h
  simp only [List.cons.injEq, Sum.inl.injEq, and_true] at h
  rw [← state_phaseOf σ, ← state_phaseOf τ, h]

private theorem encoded {σ : PhaseState} (h : 0 ≤ phaseOf σ ∧ phaseOf σ ≤ 3) : ∃ p, enc p = σ := by
  rw [← state_phaseOf σ]
  obtain ⟨h₀, h₃⟩ := h
  rcases (by omega : phaseOf σ = 0 ∨ phaseOf σ = 1 ∨ phaseOf σ = 2 ∨ phaseOf σ = 3)
    with e | e | e | e <;> rw [e]
  exacts [⟨.start, rfl⟩, ⟨.ready, rfl⟩, ⟨.bypass, rfl⟩, ⟨.served, rfl⟩]

private theorem next_iff (s t : Phase) : Next s t ↔ edge s.code t.code := by
  constructor
  · intro h
    cases h <;> simp [edge, Phase.code]
  · intro h
    cases s <;> cases t <;> simp [edge, Phase.code] at h ⊢ <;> constructor

theorem agreement : Kernel.Agreement ρ atStart step enc (· = .start) Next where
  init_iff s := by
    change s = .start ↔ s.code = 0
    cases s <;> simp [Phase.code]
  step_iff s t := by rw [next_iff, enc, enc, step_iff]

theorem closed : Kernel.Closed ρ atStart step enc where
  init σ h := encoded (by change phaseOf σ = 0 at h; omega)
  step s τ h := by
    rw [← state_phaseOf τ, enc, step_iff] at h
    exact encoded (by unfold edge at h; omega)

/-- The imported `safe` (`atStart /\ [][step]_phase`) has exactly the
encodings of reference behaviors of `Init /\ [][Next]_id`. -/
theorem safe_behaviors (σ : Behavior PhaseState) :
    (safe.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ :=
  agreement.sat_iff_full closed enc_injective observe_full σ

/-- The visible `service` steps between encoded states are the reference
`⟨Serve⟩_id` steps, and they stay encoded, so enabledness agrees too. -/
theorem serve_agreement : Kernel.AngleAgreement ρ service observe enc Serve id := by
  refine .of_closed (fun s t => ?_) (fun s τ h => ?_)
  · rw [visible_iff]
    change s.code = 1 ∧ t.code = 3 ↔ (s = .ready ∧ t = .served) ∧ ¬t = s
    cases s <;> cases t <;> simp [Phase.code]
  · rw [visible_iff] at h
    exact encoded (by omega)

private theorem conj_behaviors {K L : Behavior PhaseState → Prop} {R M : Behavior Phase → Prop}
    (safety : ∀ σ, K σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧ R τ)
    (live : ∀ τ : Behavior Phase, L (τ.map enc) ↔ M τ) (σ : Behavior PhaseState) :
    K σ ∧ L σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧ R τ ∧ M τ := by
  constructor
  · rintro ⟨hK, hL⟩
    obtain ⟨τ, rfl, hR⟩ := (safety _).1 hK
    exact ⟨τ, rfl, hR, (live τ).1 hL⟩
  · rintro ⟨τ, rfl, hR, hM⟩
    exact ⟨(safety _).2 ⟨τ, rfl, hR⟩, (live τ).2 hM⟩

/-- The imported `weak` has exactly the encodings of reference behaviors of
`Init /\ [][Next]_id /\ WF_id(Serve)`. -/
theorem weak_behaviors (σ : Behavior PhaseState) :
    (weak.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.weakFair Serve id).Sat τ :=
  conj_behaviors safe_behaviors serve_agreement.weakFair_map_iff σ

/-- The imported `strong` has exactly the encodings of reference behaviors of
`Init /\ [][Next]_id /\ SF_id(Serve)`. -/
theorem strong_behaviors (σ : Behavior PhaseState) :
    (strong.toFormula ρ).Sat σ ↔ ∃ τ : Behavior Phase, τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.strongFair Serve id).Sat τ :=
  conj_behaviors safe_behaviors serve_agreement.strongFair_map_iff σ

/-- The decoded reference behavior is unique. -/
theorem safe_unique {σ : Behavior PhaseState} (h : (safe.toFormula ρ).Sat σ) :
    ∃ τ : Behavior Phase, (τ.map enc = σ ∧
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ) ∧
      ∀ τ' : Behavior Phase, τ'.map enc = σ → τ' = τ :=
  (agreement.sat_iff_existsUnique (.of_full enc_injective observe_full)
    (closed.bracketClosed observe_full) enc_injective σ).1 h

end ServiceCycleBehaviors

/-! ## The compiled DataElab formula of `safe`, certified against its resolved input

The native importer above elaborates `safe` with its own kernel elaborator. The
same exact bytes also go through the resolver and the compiled
`DataElab.Temporal.lowerFormula`, the path the pass-to-reference safety
certificate checks (`PassReference.Quint.lowerSafetyCertified`). The registry
links the six `EXTENDS` names; `:=` resolves to the pinned Apalache excerpt.

* **Compiled** (at elaboration time): the parser, `resolveWith .levelSyntax`,
  `lowerFormula` and the certificate check run on the bytes. `by_elab` quotes
  the certificate's resolved input and the compiled form.
* **Kernel**: the quoted input certifies the quoted form (`decide`); its parts
  are read from the quoted `safe` body (`decide`); its definition bodies are
  the units of `tree`, which the parser `#guard` above matches against the
  bytes and which the native elaborator elaborates (`rfl`). The formula is then
  the reference `safety` formula by `SpecInput.certifies_toFormula`, and on
  encoded `Phase` behaviors it agrees with the reference system and with the
  native import through `safe_behaviors`.

The resolver's reference table and binding records are compiled outputs that
the kernel takes as the input; the parser is `partial`. -/

namespace ServiceCycleCertified

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next)

meta section

open Lean Elab Term

private def text : String := include_str "ServiceCycle.tla"

/-- The exact export bytes, or one edit of them that must apply. -/
private def edited (mutation : String) : TermElabM String := do
  let (old, new) ← match mutation with
    | "none" => return text
    | "guard" => pure ("service == phase = 1 /\\ phase' := 3", "service == phase = 2 /\\ phase' := 3")
    | "endpoint" => pure ("safe == atStart /\\ []([step]_phase)", "safe == atStart /\\ []([service]_phase)")
    | _ => throwError "unknown mutation {mutation}"
  let result := text.replace old new
  if result == text then throwError "mutation {mutation} does not apply"
  return result

/-- Parse, resolve and run the certified compiled lowering of unit 6, `safe`. -/
private def certifiedSafe (mutation : String) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedSpec checked signature (.declared ⟨"ServiceCycle", [.unit 6]⟩)) := do
  let .ok module := Surface.Parser.parseModule (← edited mutation) | throwError "{mutation}: parse failed"
  match Quint.lowerSafetyCertified signature "ServiceCycle" module 6 with
  | .error _ => throwError "{mutation}: resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "{mutation}: no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitInput (mutation : String) : TermElabM Lean.Expr := do
  quoteSpecInput (← certifiedSafe mutation).2.input

private def emitForm (mutation : String) : TermElabM Lean.Expr := do
  quoteForm (← certifiedSafe mutation).2.formula.form

/-- The certified form of `safe` with its observation emptied. -/
private def emitUnobserved : TermElabM Lean.Expr := do
  let .binary op (.state init) (.alwaysBracket next _) := (← certifiedSafe "none").2.formula.form
    | throwError "unexpected form"
  return node ``DataElab.Temporal.Form.binary #[toExpr op,
    node ``DataElab.Temporal.Form.state #[← quotePredicate init],
    node ``DataElab.Temporal.Form.alwaysBracket #[← quotePredicate next, ← quoteObservation []]]

/-- Lower unit `unit` of the export with the `Apalache` link replaced by the
parsed `apalache` at `id`: `some true` with a certificate, `some false`
without, `none` if resolution or lowering fails. -/
private def withApalache (id : ModuleId) (apalache : String) (unit : Nat := 6) : Option Bool := do
  let .ok module := Surface.Parser.parseModule text | none
  let .ok decoy := Surface.Parser.parseModule apalache | none
  let imports := Quint.imports.map fun (name, target) => (name, if name = "Apalache" then id else target)
  let registry := ("ServiceCycle", .parsed module imports) :: (id, .parsed decoy []) ::
    Quint.libraries.filter (·.1 != apalacheId)
  let .ok checked := resolveWith .levelSyntax registry "ServiceCycle" | none
  let .ok (_, certificate) := lowerSpecCertified checked (IntegerSource.levels checked) signature 64
    (.declared ⟨"ServiceCycle", [.unit unit]⟩) | none
  return certificate.isSome

end

/-! ### Compiled controls -/

private def excerpt (body : String) : String := "---- MODULE Apalache ----\n" ++ body ++ "\n====\n"

-- The excerpt is the first unit of the pinned `Apalache.tla`, as the parser reads it.
#guard match Surface.Parser.parseModule (excerpt "__x := __e == __x = __e") with
  | .ok parsed => SurfaceSExp.encodeModuleText parsed == SurfaceSExp.encodeModuleText Quint.apalacheModule
  | .error _ => false

-- Through the library registry, `safe` is certified.
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") == some true
-- A decoy `:=` linked at the pinned identity: the compiled lowering follows its
-- body, emits `/=`, and the certificate refuses it.
#guard withApalache apalacheId (excerpt "__x := __e == __x /= __e") == some false
-- The pinned body at another identity: `:=` is not the admitted declaration.
#guard withApalache "elsewhere/Apalache" (excerpt "__x := __e == __x = __e") == some false
-- `weak` and `strong` add fairness: lowered as before, no certificate.
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") 8 == some false
#guard withApalache apalacheId (excerpt "__x := __e == __x = __e") 9 == some false

/-! ### Quoted compiled outputs -/

private noncomputable def safeInput : SpecInput := by_elab emitInput "none"
private noncomputable def safeForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "none"
private noncomputable def guardInput : SpecInput := by_elab emitInput "guard"
private noncomputable def guardForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "guard"
private noncomputable def serviceInput : SpecInput := by_elab emitInput "endpoint"
private noncomputable def serviceForm : DataElab.Temporal.Form noPrimitives := by_elab emitForm "endpoint"
private noncomputable def unobserved : DataElab.Temporal.Form noPrimitives := by_elab emitUnobserved

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩
private def phaseId : BindingId := .declared ⟨root, [.unit 0, .member 0]⟩

theorem safe_certified : safeInput.certifies safeForm = true := by decide

/-- The kernel reads the endpoints from the quoted `safe` body: `Init` is
`atStart` (unit 3), `Next` is `step` (unit 4), the subscript is `phase`, and
the first `:=` of `step` resolves to the pinned Apalache declaration. -/
theorem safe_parts : SpecInput.parts safeInput.spec =
    some (safeInput.init, safeInput.next, safeInput.subscript) ∧
    safeInput.init = unit 3 ∧ safeInput.next = unit 4 ∧ safeInput.subscript.length = 1 ∧
    safeInput.spec.target [.unit 4, .body, .operand 0, .operand 0, .operand 0, .operand 1] =
      some (.declared apalacheAssign) := by
  decide

private def unitBody : Surface.ModuleUnit → Option Surface.Expr
  | .definition (.operator _ _ body) => some body
  | _ => none

/-- The certificate's input is `tree`: the selected body is unit 6 of `tree`,
and each recorded definition is the unit of `tree` at its home. -/
theorem safe_input_tree : some safeInput.spec.body = (tree.units[6]?).bind unitBody ∧
    safeInput.spec.home = ⟨root, [.unit 6]⟩ ∧
    safeInput.definitions = tree.units.zipIdx.filterMap fun (u, i) =>
      (unitBody u).map fun body => (unit i, ⟨root, [.unit i]⟩, body) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Meaning, derived from the general theorem -/

/-- The reference index of each phase. -/
def _root_.ServiceCycleBehaviors.Phase.index : Phase → Nat
  | .start => 0
  | .ready => 1
  | .bypass => 2
  | .served => 3

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def isPhase (ops : DataOperations V) (B : Booleans V) (s : BindingId → V) (n : Nat) : V :=
  B.ofProp (s phaseId = ops.numeral n)

/-- The reference meanings, as `SpecInput.denoteParts` computes them. -/
private noncomputable def initMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current _ => isPhase ops B current 0

private noncomputable def nextMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next =>
    Logic.or.eval B
      (Logic.or.eval B
        (Logic.or.eval B
          (Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 1))
          (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 2)))
        (Logic.and.eval B (Logic.or.eval B (isPhase ops B current 2) (isPhase ops B current 3))
          (isPhase ops B next 1)))
      (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 3))

private def read : Meaning V := fun current _ => current phaseId

/-- The compiled formula is the reference safety formula, by the general theorem. -/
private theorem formula_of_certified {input : SpecInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next : Meaning V} {observation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation)) :
    form.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨init', next', observation', parts', equal⟩ := SpecInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem safe_formula : safeForm.toFormula I rigid =
    safety I.booleans (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid safe_certified rfl

/-- One step of `step`, as propositions on the `phase` value. -/
def NextStep (s t : BindingId → V) : Prop :=
  let at_ (u : BindingId → V) (n : Nat) := u phaseId = I.data.numeral n
  (((at_ s 0 ∧ at_ t 1) ∨ (at_ s 1 ∧ at_ t 2)) ∨ ((at_ s 2 ∨ at_ s 3) ∧ at_ t 1)) ∨ (at_ s 1 ∧ at_ t 3)

private theorem holds_isPhase (s : BindingId → V) (n : Nat) :
    I.booleans.holds (isPhase I.data I.booleans s n) ↔ s phaseId = I.data.numeral n :=
  Booleans.holds_ofProp _ _

private theorem holds_next (s t : BindingId → V) :
    I.booleans.holds (nextMeaning I.data I.booleans s t) ↔ NextStep I s t := by
  simp only [nextMeaning, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds, NextStep]

/-- Every kernel behavior of the certified formula keeps `phase` at one of the
four phase numerals: the Core invariance rule on the reference formula. -/
theorem safe_invariant :
    (safeForm.toFormula I rigid).Entails
      (.always (.state fun s => ∃ p : Phase, s phaseId = I.data.numeral p.index)) := by
  rw [safe_formula]
  refine safety_invariant (fun s h => ⟨.start, (holds_isPhase I s 0).mp h⟩) ?_
  intro s t inv step
  rcases step with step | step
  · rcases (holds_next I s t).mp step with ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩
    exacts [⟨.ready, h⟩, ⟨.bypass, h⟩, ⟨.ready, h⟩, ⟨.served, h⟩]
  · simp only [Action.unchanged, Action.prime, Action.current, read, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at step
    rw [step]
    exact inv

/-- Each phase, as the valuation whose `phase` is its numeral. -/
noncomputable def encode (p : Phase) : BindingId → V := fun _ => I.data.numeral p.index

private theorem reference_sat_iff (τ : Behavior Phase) :
    (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ↔
      τ 0 = .start ∧ ∀ j, Next (τ j) (τ (j + 1)) ∨ τ (j + 1) = τ j := by
  simp only [Formula.Sat, Formula.Holds, Action.bracket, Action.unchanged, Action.prime,
    Action.current, Nat.zero_le, true_implies, id]

/-- With distinct numerals, the certified formula holds on an encoded behavior
exactly when the `Phase` behavior satisfies the reference `Init /\ [][Next]_id`. -/
theorem safe_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (safeForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ := by
  have code : ∀ p n, encode I p phaseId = I.data.numeral n ↔ p.index = n := fun _ _ =>
    distinct.eq_iff
  have same : ∀ p q, encode I q phaseId = encode I p phaseId ↔ q = p := fun p q => by
    rw [encode, encode, distinct.eq_iff]
    cases p <;> cases q <;> simp [Phase.index]
  have step : ∀ p q, NextStep I (encode I p) (encode I q) ↔ Next p q := fun p q => by
    rw [ServiceCycleBehaviors.next_iff]
    simp only [NextStep, code]
    cases p <;> cases q <;> simp [Phase.index, Phase.code, edge]
  rw [safe_formula, safety_sat_iff, reference_sat_iff]
  simp only [Behavior.map, initMeaning, holds_isPhase, holds_next, read, List.map_cons, List.map_nil,
    List.cons.injEq, and_true, code, step, same]
  cases τ 0 <;> simp [Phase.index]

/-- The two pipelines agree: on every encoded behavior, the certified compiled
formula holds exactly when the natively imported `safe` holds, by
`safe_behaviors`. -/
theorem safe_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (safeForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (safe.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [safe_map_iff I rigid distinct, ServiceCycleBehaviors.safe_behaviors]
  constructor
  · exact fun h => ⟨τ, rfl, h⟩
  · rintro ⟨τ', h, reference⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact reference

/-- Stuttering control: staying at `start` forever satisfies the certified
formula, although no step is a `step` step. -/
theorem safe_stutter : (safeForm.toFormula I rigid).Sat (Behavior.map (encode I) fun _ => Phase.start) := by
  rw [safe_formula, safety_sat_iff]
  exact ⟨(holds_isPhase I _ 0).mpr rfl, fun _ => .inr rfl⟩

/-- Observation-change control: a first step from `start` to `bypass` changes
`phase` and is no `step` step, so the certified formula rejects it. -/
theorem safe_rejects_jump (distinct : Function.Injective I.data.numeral) :
    ¬ (safeForm.toFormula I rigid).Sat
      (Behavior.map (encode I) fun j => if j = 0 then Phase.start else Phase.bypass) := by
  intro h
  rcases ((reference_sat_iff _).mp ((safe_map_iff I rigid distinct _).mp h)).2 0 with step | same
  · simp only [↓reduceIte, Nat.add_one_ne_zero] at step
    cases step
  · simp at same

end Meaning

/-! ### Kernel controls: the checked formula is bound to its endpoints, guards and observation -/

/-- Retarget the reference at `path` to `id`. -/
private def retarget (path : Path) (id : BindingId) (input : SpecInput) : SpecInput :=
  { input with spec := { input.spec with references := input.spec.references.map fun (at_, reference) =>
      if at_ = path then (at_, { reference with target := id }) else (at_, reference) } }

/-- A different selected endpoint: the resolved input of
`safe == atStart /\ []([service]_phase)` reads `Next` as `service`, and
rejects the checked `safe` form; the two certificates do not cross; and the
`safe` input with `Next` read as `service`, or `Init` read as `step`, rejects it too. -/
example : serviceInput.next = unit 2 ∧ serviceInput.certifies safeForm = false ∧
    safeInput.certifies serviceForm = false := by decide
example : { safeInput with next := unit 2 }.certifies safeForm = false := by decide
example : { safeInput with init := unit 4 }.certifies safeForm = false := by decide

/-- A different guard: with `service == phase = 2 /\ phase' := 3`, the resolved
input rejects the checked `safe` form, and the other way round. -/
example : guardInput.certifies safeForm = false := by decide
example : safeInput.certifies guardForm = false := by decide

/-- `:=` resolved to the built-in `/=` instead of the pinned Apalache declaration. -/
example : (retarget [.unit 4, .body, .operand 0, .operand 0, .operand 0, .operand 1]
    (.builtin (.symbol .infix "/=")) safeInput).certifies safeForm = false := by decide

/-- Stuttering: the checked form with an empty observation, which makes every
step a stutter step, is rejected. -/
example : safeInput.certifies unobserved = false := by decide

end ServiceCycleCertified

-- Transitive axiom audit of the behavior results.
open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``ServiceCycleBehaviors.agreement, ``ServiceCycleBehaviors.closed,
      ``ServiceCycleBehaviors.safe_behaviors, ``ServiceCycleBehaviors.serve_agreement,
      ``ServiceCycleBehaviors.weak_behaviors, ``ServiceCycleBehaviors.strong_behaviors,
      ``ServiceCycleBehaviors.safe_unique, ``ServiceCycleCertified.safe_certified,
      ``ServiceCycleCertified.safe_parts, ``ServiceCycleCertified.safe_input_tree,
      ``ServiceCycleCertified.safe_formula, ``ServiceCycleCertified.safe_invariant,
      ``ServiceCycleCertified.safe_map_iff, ``ServiceCycleCertified.safe_agrees_native,
      ``ServiceCycleCertified.safe_stutter, ``ServiceCycleCertified.safe_rejects_jump] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
