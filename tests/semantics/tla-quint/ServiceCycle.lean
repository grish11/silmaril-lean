module

import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import all Silmaril.Logic.Temporal.TLA.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
import Silmaril.Logic.Temporal.TLA.Encoding.Thms
import Silmaril.Logic.Temporal.TLA.Thms
import Silmaril.Logic.Temporal.TLA.Import.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote
-- The kernel checks below evaluate the derived `DecidableEq` instances on names and sites.
import all Silmaril.Logic.Temporal.TLA.Resolution.Names
import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Temporal.TLA.Import.Defs
meta import Silmaril.ProofFormats.TLA.SurfaceSExp.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs
meta import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote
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
    | "action" => pure ("WF_phase(service)", "WF_phase(step)")
    | "subscript" => pure ("WF_phase(service)", "WF_<<phase, phase>>(service)")
    | "stutter" => pure ("service == phase = 1 /\\ phase' := 3", "service == phase = 0 /\\ phase' := 0")
    | "atStart" => pure ("weak == safe /\\ WF_phase(service)", "weak == atStart /\\ WF_phase(service)")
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
-- `weak` and `strong` add fairness: no safety certificate (the fairness certificate is below).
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

/-! ## The compiled DataElab formulas of `weak` and `strong`, certified against their resolved input

`weak == safe /\ WF_phase(service)` and `strong == safe /\ SF_phase(service)`
go through the same resolver and compiled `lowerFormula` as `safe` above, then
through the fairness certificate (`PassReference.Quint.lowerFairCertified`).
The certificate reuses the safety certificate for `safe` unchanged, checks the
fairness action against `service` and the fairness subscript against `phase`.

* **Compiled**: the parser, `resolveWith .levelSyntax`, `lowerFormula` and the
  check run on the exact bytes; `by_elab` quotes the input and the form.
* **Kernel**: `decide` on the quoted terms; the embedded safety input is
  `safeInput` itself and the selected bodies are units of `tree` (`rfl`).
  The formulas are the reference `fairSpec` by `FairInput.certifies_toFormula`,
  and on encoded `Phase` behaviors they agree with the typed reference
  `Init /\ [][Next]_id /\ WF_id(Serve)` (resp. `SF_id(Serve)`) and with the
  native `weak_behaviors` / `strong_behaviors`.

Only this shape is certified; the parser, the resolver and the exporter stay
outside the theorem, as for `safe`. -/

namespace ServiceCycleFair

open PassReference PassReference.Quote Resolution
open DataElab hiding Diagnostic DiagnosticKind Unsupported
open ServiceCycleBehaviors (Phase Next Serve)
open ServiceCycleCertified

meta section

open Lean Elab Term

/-- Parse, resolve and run the certified compiled fairness lowering of `unit`. -/
private def certifiedFair (mutation : String) (unit : Nat) :
    TermElabM ((checked : CheckedRegistry) ×
      CertifiedFair checked signature (.declared ⟨"ServiceCycle", [.unit unit]⟩)) := do
  let .ok module := Surface.Parser.parseModule (← ServiceCycleCertified.edited mutation)
    | throwError "{mutation}: parse failed"
  match Quint.lowerFairCertified signature "ServiceCycle" module unit with
  | .error _ => throwError "{mutation}: resolution or lowering failed"
  | .ok ⟨_, _, none⟩ => throwError "{mutation}: no certificate"
  | .ok ⟨checked, _, some certificate⟩ => return ⟨checked, certificate⟩

private def emitFairInput (mutation : String) (unit : Nat) : TermElabM Lean.Expr := do
  quoteFairInput (← certifiedFair mutation unit).2.input

private def emitFairForm (mutation : String) (unit : Nat) : TermElabM Lean.Expr := do
  quoteFairForm (← certifiedFair mutation unit).2.formula.form

/-- The certified form of `weak` with its fairness observation emptied. -/
private def emitFairUnobserved : TermElabM Lean.Expr := do
  let .binary op safe (.fairness _ p _) := (← certifiedFair "none" 8).2.formula.form
    | throwError "unexpected form"
  return node ``DataElab.Temporal.Form.binary #[toExpr op, ← quoteForm safe,
    node ``DataElab.Temporal.Form.fairness #[quoteFairness .weak, ← quotePredicate p, ← quoteObservation []]]

/-- Lower unit `unit` of the (edited) export through the fairness certificate:
`some true` with a certificate, `some false` without, `none` if parsing,
resolution or lowering fails. -/
private def fairStatus (old new : String) (unit : Nat) : Option Bool := do
  let .ok module := Surface.Parser.parseModule (ServiceCycleCertified.text.replace old new) | none
  let .ok ⟨_, _, certificate⟩ := Quint.lowerFairCertified signature "ServiceCycle" module unit | none
  return certificate.isSome

end

/-! ### Compiled controls -/

-- The pinned `weak` and `strong` are certified.
#guard fairStatus "" "" 8 == some true
#guard fairStatus "" "" 9 == some true
-- `safe` has no fairness conjunct; `q_step` is an action: no fairness certificate.
#guard fairStatus "" "" 6 == some false
-- The left conjunct must be a certified safety definition: `atStart` is not.
#guard fairStatus "weak == safe /\\ WF_phase(service)" "weak == atStart /\\ WF_phase(service)" 8 ==
  some false
-- A second fairness conjunct is outside the shape.
#guard fairStatus "strong == safe /\\ SF_phase(service)"
  "strong == (safe /\\ WF_phase(service)) /\\ SF_phase(service)" 9 == some false
-- Fairness of an inline action is outside the shape.
#guard fairStatus "WF_phase(service)" "WF_phase(phase = 1 /\\ phase' := 3)" 8 == some false

/-! ### Quoted compiled outputs -/

private noncomputable def weakInput : FairInput := by_elab emitFairInput "none" 8
private noncomputable def weakForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "none" 8
private noncomputable def strongInput : FairInput := by_elab emitFairInput "none" 9
private noncomputable def strongForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "none" 9
private noncomputable def actionInput : FairInput := by_elab emitFairInput "action" 8
private noncomputable def actionForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "action" 8
private noncomputable def subscriptInput : FairInput := by_elab emitFairInput "subscript" 8
private noncomputable def subscriptForm : DataElab.Temporal.Form noPrimitives :=
  by_elab emitFairForm "subscript" 8
private noncomputable def endpointInput : FairInput := by_elab emitFairInput "endpoint" 8
private noncomputable def endpointForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "endpoint" 8
private noncomputable def guardWeakInput : FairInput := by_elab emitFairInput "guard" 8
private noncomputable def guardWeakForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "guard" 8
private noncomputable def stutterInput : FairInput := by_elab emitFairInput "stutter" 8
private noncomputable def stutterForm : DataElab.Temporal.Form noPrimitives := by_elab emitFairForm "stutter" 8
private noncomputable def unobservedFair : DataElab.Temporal.Form noPrimitives := by_elab emitFairUnobserved

private def root : ModuleId := "ServiceCycle"
private def unit (index : Nat) : BindingId := .declared ⟨root, [.unit index]⟩

theorem weak_certified : weakInput.certifies weakForm = true := by decide
theorem strong_certified : strongInput.certifies strongForm = true := by decide

/-- The kernel reads the parts from the quoted bodies: `Safe` is `safe`
(unit 6), the action is `service` (unit 2), the subscript is the single
component `phase`, and the kinds are `WF` and `SF`. -/
theorem fair_parts :
    weakInput.safe = unit 6 ∧ weakInput.action = unit 2 ∧ weakInput.subscript.length = 1 ∧
    sameFairness weakInput.kind .weak = true ∧
    strongInput.safe = unit 6 ∧ strongInput.action = unit 2 ∧ strongInput.subscript.length = 1 ∧
    sameFairness strongInput.kind .strong = true ∧
    ((FairInput.parts weakInput.spec).map fun (safe, _, action, subscript) => (safe, action, subscript)) =
      some (weakInput.safe, weakInput.action, weakInput.subscript) := by
  decide

/-- The fairness certificates embed the safety certificate's input for `safe`
unchanged, and their selected bodies are units 8 and 9 of `tree`. -/
theorem fair_input_tree : weakInput.safety = safeInput ∧ strongInput.safety = safeInput ∧
    some weakInput.spec.body = (tree.units[8]?).bind unitBody ∧ weakInput.spec.home = ⟨root, [.unit 8]⟩ ∧
    some strongInput.spec.body = (tree.units[9]?).bind unitBody ∧
    strongInput.spec.home = ⟨root, [.unit 9]⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Meaning, derived from the general theorem -/

section Meaning

variable {V : Type} (I : DataElab.Temporal.Interpretation V noPrimitives) (rigid : BindingId → V)

private noncomputable def serviceMeaning (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next => Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 3)

/-- The compiled formula is the reference formula, by the general theorem. -/
private theorem formula_of_certified {input : FairInput} {form : DataElab.Temporal.Form noPrimitives}
    (certified : input.certifies form = true) {init next action : Meaning V}
    {observation fairObservation : List (Meaning V)}
    (parts : input.denoteParts I.data I.booleans rigid = some (init, next, observation, action, fairObservation)) :
    form.toFormula I rigid = fairSpec I.booleans input.kind init next observation action fairObservation := by
  obtain ⟨_, _, _, _, _, parts', equal⟩ := FairInput.certifies_toFormula I rigid certified
  rw [parts] at parts'
  cases parts'
  exact equal

theorem weak_formula : weakForm.toFormula I rigid =
    fairSpec I.booleans .weak (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid weak_certified rfl

theorem strong_formula : strongForm.toFormula I rigid =
    fairSpec I.booleans .strong (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) [read] :=
  formula_of_certified I rigid strong_certified rfl

private theorem holds_service (s t : BindingId → V) :
    I.booleans.holds (serviceMeaning I.data I.booleans s t) ↔
      s phaseId = I.data.numeral 1 ∧ t phaseId = I.data.numeral 3 := by
  simp only [serviceMeaning, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- `⟨service⟩_phase` between encoded states is the reference `⟨Serve⟩_id`. -/
private theorem serve_step (distinct : Function.Injective I.data.numeral) (p q : Phase) :
    fairStep I.booleans (serviceMeaning I.data I.booleans) [read] (encode I p) (encode I q) ↔
      Action.angle Serve id p q := by
  simp only [fairStep, holds_service, subscriptValue, ServiceCycleCertified.read, encode, List.map_cons, List.map_nil, ne_eq,
    List.cons.injEq, and_true, distinct.eq_iff, Action.angle, Action.unchanged, Action.prime,
    Action.current, Serve, id]
  cases p <;> cases q <;> simp [Phase.index]

/-- `ENABLED ⟨service⟩_phase` at an encoded state is `ENABLED ⟨Serve⟩_id`.
The kernel successor ranges over every valuation, not only encoded ones. -/
private theorem serve_enabled (distinct : Function.Injective I.data.numeral) (p : Phase) :
    fairEnabled I.booleans (serviceMeaning I.data I.booleans) [read] (encode I p) ↔
      (Action.angle Serve id).enabled p := by
  constructor
  · rintro ⟨t, step, _⟩
    rw [holds_service] at step
    have ready : p = .ready := by
      have := distinct step.1
      cases p <;> simp_all [Phase.index]
    exact ⟨.served, by subst ready; simp [Action.angle, Action.unchanged, Action.prime, Action.current,
      Serve]⟩
  · rintro ⟨q, step⟩
    exact ⟨encode I q, (serve_step I distinct p q).mpr step⟩

private theorem fair_map_iff (distinct : Function.Injective I.data.numeral) (kind : Surface.Fairness)
    (τ : Behavior Phase) :
    (fairClause I.booleans kind (serviceMeaning I.data I.booleans) [read]).Sat (τ.map (encode I)) ↔
      (fairPremise kind fun j => (Action.angle Serve id).enabled (τ j)) →
        ∀ i, ∃ j, i ≤ j ∧ Action.angle Serve id (τ j) (τ (j + 1)) := by
  rw [fairClause_sat_iff]
  simp only [Behavior.map, serve_enabled I distinct, serve_step I distinct]

/-- With distinct numerals, the certified `weak` holds on an encoded behavior
exactly when the `Phase` behavior satisfies `Init /\ [][Next]_id /\ WF_id(Serve)`. -/
theorem weak_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (weakForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.weakFair Serve id).Sat τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [weak_formula]
  refine and_congr safe ((fair_map_iff I distinct .weak τ).trans ?_)
  rw [Formula.Sat, Formula.holds_weakFair]
  simp only [fairPremise, Nat.zero_le, true_and, true_implies]

/-- The same for the certified `strong` and `SF_id(Serve)`. -/
theorem strong_map_iff (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (strongForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (Formula.conj (.state (· = .start)) (.alwaysBracket Next id)).Sat τ ∧
        (Formula.strongFair Serve id).Sat τ := by
  have safe := safe_map_iff I rigid distinct τ
  rw [safe_formula] at safe
  rw [strong_formula]
  refine and_congr safe ((fair_map_iff I distinct .strong τ).trans ?_)
  rw [Formula.Sat, Formula.holds_strongFair]
  simp only [fairPremise, Nat.zero_le, true_implies]

/-- The two pipelines agree: on every encoded behavior, the certified compiled
`weak` holds exactly when the natively imported `weak` holds, by `weak_behaviors`. -/
theorem weak_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (weakForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (weak.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [weak_map_iff I rigid distinct, ServiceCycleBehaviors.weak_behaviors]
  constructor
  · exact fun ⟨s, f⟩ => ⟨τ, rfl, s, f⟩
  · rintro ⟨τ', h, s, f⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact ⟨s, f⟩

/-- The same for `strong`, by `strong_behaviors`. -/
theorem strong_agrees_native (distinct : Function.Injective I.data.numeral) (τ : Behavior Phase) :
    (strongForm.toFormula I rigid).Sat (τ.map (encode I)) ↔
      (strong.toFormula ρ).Sat (τ.map ServiceCycleBehaviors.enc) := by
  rw [strong_map_iff I rigid distinct, ServiceCycleBehaviors.strong_behaviors]
  constructor
  · exact fun ⟨s, f⟩ => ⟨τ, rfl, s, f⟩
  · rintro ⟨τ', h, s, f⟩
    obtain rfl : τ' = τ := funext fun i => ServiceCycleBehaviors.enc_injective (congrFun h i)
    exact ⟨s, f⟩

/-! ### Weak versus strong: the bypass cycle -/

/-- `start`, then `ready`, `bypass`, `ready`, `bypass`, … forever: `service` is
enabled infinitely often but never continuously, and never taken. -/
def bypassRun : Behavior Phase
  | 0 => .start
  | n + 1 => if n % 2 = 0 then .ready else .bypass

private theorem bypassRun_enc : bypassRun.map ServiceCycleBehaviors.enc = (lasso 2).map state := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : n % 2 = 0 <;>
      simp [bypassRun, lasso, h, Behavior.map, ServiceCycleBehaviors.enc, ServiceCycleBehaviors.Phase.code]

/-- The certified `weak` accepts the bypass cycle and the certified `strong`
rejects it (through the native `bypass_lasso`). -/
theorem bypass_weak_not_strong (distinct : Function.Injective I.data.numeral) :
    (weakForm.toFormula I rigid).Sat (bypassRun.map (encode I)) ∧
      ¬ (strongForm.toFormula I rigid).Sat (bypassRun.map (encode I)) := by
  rw [weak_agrees_native I rigid distinct, strong_agrees_native I rigid distinct, bypassRun_enc]
  exact bypass_lasso

/-! ### The fairness subscript: staying `ready` -/

/-- `start`, then `ready` forever: `⟨service⟩_phase` is enabled continuously
and never taken. -/
def stuckRun : Behavior Phase := fun j => if j = 0 then .start else .ready

/-- The certified `weak` rejects staying `ready`. -/
theorem weak_rejects_stuck (distinct : Function.Injective I.data.numeral) :
    ¬ (weakForm.toFormula I rigid).Sat (stuckRun.map (encode I)) := by
  rw [weak_map_iff I rigid distinct]
  rintro ⟨_, fair⟩
  rw [Formula.Sat, Formula.holds_weakFair] at fair
  have enabled : ∀ j, 1 ≤ j → (Action.angle Serve id).enabled (stuckRun j) := fun j hj =>
    ⟨.served, by simp [stuckRun, show j ≠ 0 by omega, Action.angle, Action.unchanged, Action.prime,
      Action.current, Serve]⟩
  obtain ⟨j, -, step⟩ := fair ⟨1, Nat.zero_le _, enabled⟩ 0 (Nat.zero_le _)
  simp [stuckRun, Action.angle, Serve] at step

/-- With the fairness subscript emptied, `⟨service⟩_<<>>` is never enabled,
so the reference formula accepts staying `ready`: the subscript is load-bearing. -/
theorem unobserved_accepts_stuck (distinct : Function.Injective I.data.numeral) :
    (fairSpec I.booleans .weak (initMeaning I.data I.booleans) (nextMeaning I.data I.booleans) [read]
      (serviceMeaning I.data I.booleans) []).Sat (stuckRun.map (encode I)) := by
  rw [fairSpec_sat_iff, ← safe_formula I (encode I .start), safe_map_iff I _ distinct]
  refine ⟨⟨rfl, fun j _ => ?_⟩, fun ⟨i, h⟩ => absurd (h i le_rfl) fun ⟨_, _, ne⟩ => ne rfl⟩
  by_cases h : j = 0
  · subst h; exact .inl (by simp [stuckRun]; exact .begin)
  · exact .inr (by simp [Action.unchanged, Action.prime, Action.current, stuckRun, h])

/-! ### Raw versus nonstuttering enabledness: `service == phase = 0 /\ phase' := 0` -/

private noncomputable def stutterService (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next => Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 0)

private noncomputable def stutterNext (ops : DataOperations V) (B : Booleans V) : Meaning V :=
  fun current next =>
    Logic.or.eval B
      (Logic.or.eval B
        (Logic.or.eval B
          (Logic.and.eval B (isPhase ops B current 0) (isPhase ops B next 1))
          (Logic.and.eval B (isPhase ops B current 1) (isPhase ops B next 2)))
        (Logic.and.eval B (Logic.or.eval B (isPhase ops B current 2) (isPhase ops B current 3))
          (isPhase ops B next 1)))
      (stutterService ops B current next)

theorem stutter_certified : stutterInput.certifies stutterForm = true := by decide

theorem stutter_formula : stutterForm.toFormula I rigid =
    fairSpec I.booleans .weak (initMeaning I.data I.booleans) (stutterNext I.data I.booleans) [read]
      (stutterService I.data I.booleans) [read] :=
  formula_of_certified I rigid stutter_certified rfl

private theorem holds_stutterService (s t : BindingId → V) :
    I.booleans.holds (stutterService I.data I.booleans s t) ↔
      s phaseId = I.data.numeral 0 ∧ t phaseId = I.data.numeral 0 := by
  simp only [stutterService, isPhase, eval_ofProp, Booleans.holds_ofProp, Logic.holds]

/-- In the mutated export every `service` step keeps `phase`. At `phase = 0`
the raw `ENABLED service` holds but `ENABLED ⟨service⟩_phase` does not; the
certified compiled `weak` accepts staying at `start` forever, while the same
formula with the raw test (`weakFairWhen` with `Action.enabled`) rejects it. -/
theorem stutter_raw_differs :
    (stutterForm.toFormula I rigid).Sat (fun _ => encode I .start) ∧
    (∀ s : BindingId → V, s phaseId = I.data.numeral 0 →
      (∃ t, I.booleans.holds (stutterService I.data I.booleans s t)) ∧
        ¬ fairEnabled I.booleans (stutterService I.data I.booleans) [read] s) ∧
    ¬ (Formula.weakFairWhen (fun s t => I.booleans.holds (stutterService I.data I.booleans s t))
        (subscriptValue [read])
        (Action.enabled fun s t => I.booleans.holds (stutterService I.data I.booleans s t))).Sat
      (fun _ => encode I .start) := by
  have never : ∀ s : BindingId → V, s phaseId = I.data.numeral 0 →
      ¬ fairEnabled I.booleans (stutterService I.data I.booleans) [read] s := by
    rintro s hs ⟨t, step, ne⟩
    rw [holds_stutterService] at step
    exact ne (by simp [subscriptValue, ServiceCycleCertified.read, step.2, hs])
  refine ⟨?_, fun s hs => ⟨⟨s, (holds_stutterService I s s).mpr ⟨hs, hs⟩⟩, never s hs⟩, ?_⟩
  · rw [stutter_formula, fairSpec_sat_iff, safety_sat_iff]
    exact ⟨⟨(holds_isPhase I _ 0).mpr rfl, fun _ => .inr rfl⟩,
      fun ⟨i, h⟩ => absurd (h i le_rfl) (never _ rfl)⟩
  · rw [Formula.Sat, Formula.holds_weakFairWhen]
    intro fair
    obtain ⟨j, -, -, same⟩ := fair ⟨0, le_rfl, fun _ _ =>
      ⟨encode I .start, (holds_stutterService I _ _).mpr ⟨rfl, rfl⟩⟩⟩ 0 le_rfl
    exact same rfl

end Meaning

/-! ### Kernel controls: the checked formula is bound to its kind, action, subscript and endpoints -/

/-- Weak versus strong: the certificates do not cross, and the kind is checked. -/
example : weakInput.certifies strongForm = false ∧ strongInput.certifies weakForm = false := by decide
example : { weakInput with kind := .strong }.certifies weakForm = false := by decide

/-- A changed fairness action: `WF_phase(step)` reads the action as `step`. -/
example : actionInput.action = unit 4 ∧ actionInput.certifies weakForm = false ∧
    weakInput.certifies actionForm = false := by decide
example : { weakInput with action := unit 4 }.certifies weakForm = false := by decide

/-- A changed fairness subscript: `WF_<<phase, phase>>(service)` has two
components; an empty subscript or an emptied observation is rejected. -/
example : subscriptInput.subscript.length = 2 ∧ subscriptInput.certifies weakForm = false ∧
    weakInput.certifies subscriptForm = false := by decide
example : { weakInput with subscript := [] }.certifies weakForm = false := by decide
example : weakInput.certifies unobservedFair = false := by decide

/-- A mutated endpoint: with `safe == atStart /\ []([service]_phase)`, the
embedded safety input reads `Next` as `service`; the certificates do not cross.
`Safe` read as `atStart`, or the safety input of the mutated `safe`, is rejected. -/
example : endpointInput.safety.next = unit 2 ∧ endpointInput.certifies weakForm = false ∧
    weakInput.certifies endpointForm = false := by decide
example : { weakInput with safe := unit 3 }.certifies weakForm = false := by decide
example : { weakInput with safety := serviceInput }.certifies weakForm = false := by decide

/-- A changed guard of `service`, which is both a `step` branch and the fairness action. -/
example : guardWeakInput.certifies weakForm = false ∧ weakInput.certifies guardWeakForm = false := by decide

/-- The stuttering `service`: the certificates do not cross. -/
example : stutterInput.certifies weakForm = false ∧ weakInput.certifies stutterForm = false := by decide

end ServiceCycleFair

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
      ``ServiceCycleCertified.safe_stutter, ``ServiceCycleCertified.safe_rejects_jump,
      ``ServiceCycleFair.weak_certified, ``ServiceCycleFair.strong_certified, ``ServiceCycleFair.fair_parts,
      ``ServiceCycleFair.fair_input_tree, ``ServiceCycleFair.weak_formula, ``ServiceCycleFair.strong_formula,
      ``ServiceCycleFair.weak_map_iff, ``ServiceCycleFair.strong_map_iff,
      ``ServiceCycleFair.weak_agrees_native, ``ServiceCycleFair.strong_agrees_native,
      ``ServiceCycleFair.bypass_weak_not_strong, ``ServiceCycleFair.weak_rejects_stuck,
      ``ServiceCycleFair.unobserved_accepts_stuck, ``ServiceCycleFair.stutter_certified,
      ``ServiceCycleFair.stutter_formula, ``ServiceCycleFair.stutter_raw_differs,
      ``PassReference.FairInput.certifies_toFormula, ``PassReference.CertifiedFair.toFormula_eq,
      ``PassReference.fairSpec_sat_iff, ``PassReference.CertifiedFair.sat_iff,
      ``PassReference.fairSpec_strong_weak, ``PassReference.lowerFairCertified_fst,
      ``PassReference.Input.checkObservation_denote] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} uses unexpected axiom {ax}"
