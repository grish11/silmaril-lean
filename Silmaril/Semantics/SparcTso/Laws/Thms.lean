module

public import Silmaril.Semantics.SparcTso.Laws.Defs
import Silmaril.Proofs.Semantics.SparcTso.Laws.Cmd

/-!
# SPARC TSO: laws of parallel programming (§3.3.1)

Kavanagh–Brookes (arXiv:1711.00931v4) §3.3.1. The laws below need only the
identification of pomsets up to isomorphism (`CmdEquiv`):

* `(c₁;c₂);c₃ ≡ c₁;(c₂;c₃)` (`CmdEquiv.seq_assoc`),
* `c₁ ∥ c₂ ≡ c₂ ∥ c₁` (`CmdEquiv.par_comm`),
* `(c₁ ∥ c₂) ∥ c₃ ≡ c₁ ∥ (c₂ ∥ c₃)` (`CmdEquiv.par_assoc`),
* `(if b then c₁ else c₂);c₃ ≡ if b then c₁;c₃ else c₂;c₃` (`CmdEquiv.ite_seq`).

They rest on `P_T(c₁;c₂) ≈ P_T(c₁) ⊳ P_T(c₂)` (`pt_seq`): flushing twice is flushing
once up to isomorphism.

`skip ∥ c ≢ c`, as the paper notes, already for `c = (x := v)` and even up to
`δ`-identification: `x := v` can end with its write still buffered, while every
parallel composition ends with an empty buffer (`not_cmdEquiv_skip_par`,
`not_cmdEquivSkip_skip_par`). Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Laws`.
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- `P_T(c₁;c₂)` and `P_T(c₁) ⊳ P_T(c₂)` agree up to isomorphism. -/
theorem Cmd.pt_seq_kequiv (c₁ c₂ : Cmd Loc Val) :
    KEquiv (Cmd.seq c₁ c₂).pt (kcomp c₁.pt c₂.pt) :=
  Proofs.Semantics.SparcTso.Laws.pt_seq c₁ c₂

theorem CmdEquiv.seq_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.seq (Cmd.seq c₁ c₂) c₃) (Cmd.seq c₁ (Cmd.seq c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.seq_assoc c₁ c₂ c₃

theorem CmdEquiv.par_comm (c₁ c₂ : Cmd Loc Val) : CmdEquiv (Cmd.par c₁ c₂) (Cmd.par c₂ c₁) :=
  Proofs.Semantics.SparcTso.Laws.par_comm c₁ c₂

theorem CmdEquiv.par_assoc (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.par (Cmd.par c₁ c₂) c₃) (Cmd.par c₁ (Cmd.par c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.par_assoc c₁ c₂ c₃

theorem CmdEquiv.ite_seq (b : BExp Loc Val) (c₁ c₂ c₃ : Cmd Loc Val) :
    CmdEquiv (Cmd.seq (Cmd.ite b c₁ c₂) c₃) (Cmd.ite b (Cmd.seq c₁ c₃) (Cmd.seq c₂ c₃)) :=
  Proofs.Semantics.SparcTso.Laws.ite_seq b c₁ c₂ c₃

theorem CmdEquiv.refl (c : Cmd Loc Val) : CmdEquiv c c :=
  Proofs.Semantics.SparcTso.Laws.kequiv_refl c.pt

theorem CmdEquiv.symm {c c' : Cmd Loc Val} (h : CmdEquiv c c') : CmdEquiv c' c :=
  Proofs.Semantics.SparcTso.Laws.kequiv_symm h

theorem CmdEquiv.trans {c c' c'' : Cmd Loc Val} (h₁ : CmdEquiv c c') (h₂ : CmdEquiv c' c'') :
    CmdEquiv c c'' :=
  Proofs.Semantics.SparcTso.Laws.kequiv_trans h₁ h₂

/-- Every `P_T` triple of `c₁ ∥ c₂` ends with an empty buffer. -/
theorem Cmd.pt_par_buf {c₁ c₂ : Cmd Loc Val} {L : Buf Loc Val}
    {q : TPomset Loc Val × Buf Loc Val} (h : q ∈ (Cmd.par c₁ c₂).pt L) : q.2 = [] :=
  Proofs.Semantics.SparcTso.Laws.pt_par_buf h

/-- `skip ∥ (x := v) ≢ x := v`. -/
theorem not_cmdEquiv_skip_par (x : Loc) (v : Val) :
    ¬ CmdEquiv (Cmd.par .skip (Cmd.assign x (.val v))) (Cmd.assign x (.val v)) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSim_skip_par x v (h []).2

/-- `skip ∥ (x := v) ≢ x := v`, even up to `δ`-identification. -/
theorem not_cmdEquivSkip_skip_par (x : Loc) (v : Val) :
    ¬ CmdEquivSkip (Cmd.par .skip (Cmd.assign x (.val v))) (Cmd.assign x (.val v)) := fun h =>
  Proofs.Semantics.SparcTso.Laws.not_setSimSkip_skip_par x v (h []).2

end Silmaril.Semantics.SparcTso
