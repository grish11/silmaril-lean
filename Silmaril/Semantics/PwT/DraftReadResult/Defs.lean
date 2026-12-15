module

public import Silmaril.Semantics.PwT.DraftRead.Defs
public import Silmaril.Semantics.PwT.Model.Defs

/-!
# Named READ results in the artifact evaluation draft

The Leaky Semicolon, Defs. 4.2–4.4 and 9.4, at
`weakmemory/pwt` revision `db71212434a3d661a882c150458b4337ed68589e`.
Model supplies the ordinary pomset and a bijection from event names.
All logical comparisons here use the indicated finite value domain.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

namespace DraftRead

def EquivOn (a : DraftRead) (p q : Formula) : Prop :=
  ∀ w, a.InDomain w → (p.Holds w ↔ q.Holds w)

/-- R1 tests guard overlap before conjoining Qx. -/
def ExclusiveOn (a : DraftRead) : Prop :=
  ∀ w, a.InDomain w → ∀ e ∈ a.events, ∀ f ∈ a.events,
    (a.guard e).Holds w → (a.guard f).Holds w → e = f

/-- The fixed-location clauses with explicit value and guard witnesses.
R6 uses the syntactic reading below Def. 9.4. Each supported guard
omits all event registers. Off-support guards are immaterial. -/
structure Clauses (a : DraftRead) (α : ThreadId) (P : Model) : Prop where
  events : ∀ e, e ∈ P.events ↔ e ∈ a.events
  exclusive : a.ExclusiveOn
  label : ∀ e ∈ P.events, P.label e = ⟨.load false a.mode a.x (a.value e), α⟩
  pre : ∀ e ∈ P.events, a.EquivOn (P.pre e) (a.pre e)
  outside : ∀ e ∉ P.events, P.pre e = .ff
  transform : ∀ D p, a.EquivOn (P.transform D p) (a.transform D p)
  termination : a.EquivOn P.termination a.termination
  fresh : ∀ e ∈ a.events, (a.guard e).usedERegs = []

/-- Include X2. The other finite-domain transformer and termination
laws follow from the clauses alone. No Coq WF instance is assumed. -/
structure Result (a : DraftRead) (α : ThreadId) (P : Model) : Prop
    extends a.Clauses α P where
  disj : ∀ D p q, a.EquivOn (P.transform D (p.disj q)) ((P.transform D p).disj (P.transform D q))

/-- Def. 9.4 specifies no additional order constraint beyond M6.
Restrict the supplied strict order to the listed names. -/
noncomputable def named (a : DraftRead) (α : ThreadId) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) : Model :=
  Model.ofNamed a.events (fun e => ⟨.load false a.mode a.x (a.value e), α⟩)
    edge irr trans a.pre a.transform a.termination

/-- Change only preconditions outside the carrier. M3a uses ff and
Coq uses tt. The ordinary pomset and name bijection are unchanged. -/
def withOutside (P : Model) (k : Formula) : Model :=
  { P with pre := fun e => if e ∈ P.events then P.pre e else k }

end DraftRead
end Silmaril.Semantics.PwT
