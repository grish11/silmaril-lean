module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Machine.BPF.Verifier.Thms
import Silmaril.Proofs.Machine.BPF.CallSafety.Memory
import Silmaril.Proofs.Machine.BPF.CallSafety.Sound

public section
namespace Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {H K σ : Type} {policy : Policy H K} {cfg : Config} {p : Program H K}
    {env : Environment H K σ} {w : World σ} {ctx : Word} {fuel n : Nat} {t : State σ}

theorem region_load (cfg : Config) {m : Memory} {v : Word} {len : Nat}
    (h : Region m v len) {size : Size} {off : Off} (ok : within size off len) :
    ∃ x, m.load cfg.host cfg.aligned size (v + off.signExtend 64) = .ok x :=
  Proofs.Machine.BPF.CallSafety.region_load cfg h ok

theorem models (hc : Contract policy env) :
    Verifier.Models (system policy cfg p env) Covers (entry policy) (transfer policy p) :=
  Proofs.Machine.BPF.CallSafety.models hc

theorem certificate_sound {cert : List Facts} (hc : Contract policy env)
    (ok : Verifier.checkCert (entry policy) (transfer policy p) cert = true) :
    Verifier.Safe (system policy cfg p env) :=
  Verifier.checkCert_sound (models hc) ok

/-- All reachable requests are permitted, even when the environment has no reply. -/
theorem check_sound (hc : Contract policy env) (ok : check policy fuel p = true) :
    Verifier.Safe (system policy cfg p env) :=
  certificate_sound hc ok

/-- Every fault is an explicit external rejection. In particular, a non-failing
environment rules out every fault, without requiring a termination proof. -/
theorem Run_failure (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) {e : Fault}
    (path : Run cfg p env n (initial w ctx) (.stop (.fault e) t)) :
    ExternalFailure policy cfg p env e t :=
  Proofs.Machine.BPF.CallSafety.failure (check_sound hc ok) path
    (.start ⟨w, ctx, input, rfl⟩) e t rfl

theorem Run_noUB (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) (e : UB) :
    ¬ Run cfg p env n (initial w ctx) (.stop (.fault (.ub e)) t) := by
  intro path
  cases (Run_failure hc ok input path).1

theorem run_noUB (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) {d : Driver H K σ}
    (allowed : Follows cfg p env d n (initial w ctx)) (e : UB) :
    run cfg p d n (initial w ctx) ≠ .stop (.fault (.ub e)) t :=
  fun eq => Run_noUB hc ok input e (eq ▸ run_sound d allowed)

variable {calls : Policy Imm KfuncId} {host : Endian} {profile : Profile}
    {features : Features} {bs : List Byte}

theorem checkBytes_iff :
    checkBytes calls host profile features fuel bs = true ↔
      ∃ p, fromBytes host profile features bs = some p ∧ check calls fuel p = true :=
  Verifier.translated_accepts _ _ _

theorem RunBytes_noUB {env : Environment Imm KfuncId σ} (hc : Contract calls env)
    (ok : checkBytes calls cfg.host profile features fuel bs = true)
    (input : calls.context.holds w.memory ctx) (e : UB) :
    ¬ RunBytes cfg profile features bs env n (initial w ctx) (.stop (.fault (.ub e)) t) := by
  obtain ⟨p, dec, yes⟩ := checkBytes_iff.mp ok
  simp only [RunBytes, dec]
  exact Run_noUB hc yes input e

end Silmaril.Machine.BPF.CallSafety
