module

public import Silmaril.Computability.Pds.Pack.Defs
public import Silmaril.Computability.Pds.Wire.Thms
public import Silmaril.Computability.Pds.Grammar.Thms
public import Silmaril.Computability.Pds.Store.Thms
public import Silmaril.Computability.Pds.Raw.Thms
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Machine.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Pack

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Checker
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Raw
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Wire
open Turing

/-! ## Runs, with their counts rewritten -/

theorem RunsTo.cast {k k' : Nat} {c c' : TM2.Cfg palph PLbl St}
    (h : RunsTo packProgram k c c') (e : k = k') : RunsTo packProgram k' c c' := e ▸ h

/-! ## The wiring: the grammar's side embeds -/

/-- The labels at which the packer runs the grammar. -/
def IsQ (l : PLbl) : Prop := ∃ q, l = PLbl.q q

theorem embeds_gHalt : Embeds IsQ gHalt packProgram := by
  rintro _ ⟨q, rfl⟩
  rfl

theorem embeds_gStay : Embeds IsQ gStay packProgram := by
  rintro _ ⟨q, rfl⟩
  rfl

theorem gHalt_off : ∀ l, ¬ IsQ l → gHalt l = .halt := by
  intro l hl
  cases l with
  | q q => exact absurd ⟨q, rfl⟩ hl
  | cv d => rfl
  | sp d => rfl
  | tk => rfl
  | ez => rfl
  | ew => rfl
  | ex => rfl
  | ef => rfl
  | cr => rfl
  | tw => rfl
  | ok => rfl
  | a1 d => rfl
  | a2 d => rfl
  | hand => rfl

theorem gStay_off : ∀ l, ¬ IsQ l → gStay l = .goto fun _ => l := by
  intro l hl
  cases l with
  | q q => exact absurd ⟨q, rfl⟩ hl
  | cv d => rfl
  | sp d => rfl
  | tk => rfl
  | ez => rfl
  | ew => rfl
  | ex => rfl
  | ef => rfl
  | cr => rfl
  | tw => rfl
  | ok => rfl
  | a1 d => rfl
  | a2 d => rfl
  | hand => rfl

/-! ## #7500's fields, valid at the packer's labels -/

section Fields

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPState_valid : Valid M fPState :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .sn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .sn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .st .p1)) (PLbl.q (.tag .st .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPStates_valid : Valid M fPStates :=
  listF_valid fPState (fPState_valid M hM) .c0 (.q (.lst .states .l1)) (.q (.lst .states .l2))
    (.q (.lst .states .loop)) (.cv .decl) (by rw [hM]; rfl) (by rw [hM]; rfl)
    (by rw [hM]; rfl) rfl rfl

theorem fPLetter_valid : Valid M fPLetter :=
  unaryF_valid _ (.q (.num .le .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPLetters_valid : Valid M fPLetters :=
  listF_valid fPLetter (fPLetter_valid M hM) .c0 (.q (.lst .letters .l1))
    (.q (.lst .letters .l2)) (.q (.lst .letters .loop)) (.cv .letr) (by rw [hM]; rfl)
    (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

theorem fPPush_valid : Valid M fPPush :=
  unaryF_valid _ (PLbl.q (.num .pu .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPTarget_valid : Valid M fPTarget :=
  prodF_valid _ (unaryF_valid _ (PLbl.q (.num .lc .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (listF_valid fPPush (fPPush_valid M hM) .c2 (PLbl.q (.lst .push .l1))
      (PLbl.q (.lst .push .l2)) (PLbl.q (.lst .push .loop)) (PLbl.q (.lst .targets .loop))
      (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl) rfl

theorem fPRule_valid : Valid M fPRule :=
  prodF_valid _ (unaryF_valid _ (PLbl.q (.num .rs .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (prodF_valid _
      (unaryF_valid _ (PLbl.q (.num .rp .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      _ (listF_valid fPTarget (fPTarget_valid M hM) .c1 (PLbl.q (.lst .targets .l1))
        (PLbl.q (.lst .targets .l2)) (PLbl.q (.lst .targets .loop))
        (PLbl.q (.lst .rules .loop)) (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl)
        rfl rfl) rfl) rfl

theorem fPRules_valid : Valid M fPRules :=
  listF_valid fPRule (fPRule_valid M hM) .c0 (PLbl.q (.lst .rules .l1))
    (PLbl.q (.lst .rules .l2)) (PLbl.q (.lst .rules .loop)) .tk (by rw [hM]; rfl)
    (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

end Fields

/-! ## Tokens, bits and records -/

theorem tokensBits_append (a b : List Tok) :
    tokensBits (a ++ b) = tokensBits a ++ tokensBits b := by
  simp [tokensBits]

theorem tokensBits_cons (t : Tok) (ts : List Tok) :
    tokensBits (t :: ts) = tokenBits t ++ tokensBits ts := by
  simp [tokensBits]

theorem encListB_tokens {α : Type} (eb : α → List Bool) (et : α → List Tok)
    (h : ∀ a, eb a = tokensBits (et a)) (xs : List α) :
    encListB eb xs = tokensBits (encListWith et xs) := by
  unfold encListB encListWith
  rw [tokensBits_append]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.flatMap_cons, tokensBits_append, h, ih]

theorem encStateB_tokens (x : Nat ⊕ Nat) : encStateB x = tokensBits (encState x) := by
  cases x <;> rfl

theorem encListB_states (xs : List (Nat ⊕ Nat)) :
    encListB encStateB xs = tokensBits (encListWith encState xs) :=
  encListB_tokens _ _ encStateB_tokens xs

theorem encListB_letters (cs : List Nat) :
    encListB encNum cs = tokensBits (encListWith encNat cs) :=
  encListB_tokens _ _ (fun _ => rfl) cs

theorem splitToks_append (a b : List Tok) : splitToks (a ++ b) = splitToks a ++ splitToks b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [splitToks, ih]

theorem splitToks_cons (t : Tok) (ts : List Tok) :
    splitToks (t :: ts) = splitToks [t] ++ splitToks ts := by
  rw [← splitToks_append]
  rfl

theorem splitToks_encNat (n : Nat) (ts : List Tok) :
    splitToks (encNat n ++ ts) = (encNat n).map WSym.tok ++ WSym.sep :: splitToks ts := by
  induction n with
  | zero => simp [encNat, splitToks]
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by
      simp [encNat, List.replicate_succ]
    rw [hu, List.cons_append, splitToks, ih]
    simp

theorem splitToks_letters (cs : List Nat) : splitToks (cs.flatMap encNat) = letterStore cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, splitToks_encNat, ih]
    simp [letterStore, storeSyms, recSyms]

/-! ## The record writer, the stripper, and the list writer -/

theorem upd_out (bs : List Bool) (o o' : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.out o' = stks bs o' cs := by
  funext k
  cases k with
  | inp => rw [Function.update_of_ne (by simp)]; rfl
  | out => rw [Function.update_self]; rfl
  | ctr d => rw [Function.update_of_ne (by simp)]; rfl

theorem step_cv (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (t : Tok) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs ((tokenBits t).reverse ++ o) cs E)
      = some (pcfg .start self bs o cs (Function.update E d (splitToks [t] ++ E d))) := by
  cases t <;>
  · show some (TM2.stepAux (packProgram self) _ _) = _
    rw [hM]
    simp [cvGen, popEcho, pushRec, TM2.stepAux, tokenBits, extStk_update_inl,
      extStk_update_inr, extStk_inl, extStk_inr, stks, upd_out, pcfg, extCfg, cfg, splitToks]

theorem step_cv_nil (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs [] cs E)
      = some (pcfg .start exit bs [] cs E) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  simp [cvGen, popEcho, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg,
    extCfg, cfg]

theorem step_sp_u (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    TM2.step packProgram (pcfg .start (.sp d) bs o cs (Function.update E d (.tok .u :: R)))
      = some (pcfg .start (.sp d) bs o cs (Function.update E d R)) := by
  show some (TM2.stepAux (spStmt d) _ _) = _
  simp [spStmt, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg]

theorem step_sp_s (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    TM2.step packProgram
        (pcfg .start (.sp d) bs o cs (Function.update E d (.tok .s :: .sep :: R)))
      = some (pcfg .start (spCont d) bs o cs (Function.update E d R)) := by
  show some (TM2.stepAux (spStmt d) _ _) = _
  simp [spStmt, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg]

/-- **The record writer, token by token.** -/
theorem cv_run (d : Dst) (self exit : PLbl) (hM : packProgram self = cvGen d self exit)
    (bs : List Bool) (cs : Ctr → List Unit) :
    ∀ (ts : List Tok) (o : List Bool) (E : Dst → List WSym),
      RunsTo packProgram ts.length (pcfg .start self bs ((tokensBits ts).reverse ++ o) cs E)
        (pcfg .start self bs o cs (Function.update E d (splitToks ts ++ E d))) := by
  intro ts
  induction ts with
  | nil =>
    intro o E
    simp only [tokensBits, List.flatMap_nil, List.reverse_nil, List.nil_append]
    rw [show splitToks [] = [] from rfl, List.nil_append, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons t ts ih =>
    intro o E
    have hb : (tokensBits (t :: ts)).reverse ++ o
        = (tokensBits ts).reverse ++ ((tokenBits t).reverse ++ o) := by
      rw [tokensBits_cons, List.reverse_append, List.append_assoc]
    rw [hb]
    have h2 := RunsTo.one (step_cv d self exit hM t bs o cs
      (Function.update E d (splitToks ts ++ E d)))
    rw [Function.update_idem, Function.update_self, ← List.append_assoc,
      ← splitToks_cons] at h2
    exact RunsTo.trans (ih _ E) h2

/-- **The stripper**: a unary prefix, its terminator and its separator. -/
theorem sp_run (d : Dst) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (R : List WSym) :
    ∀ n : Nat, RunsTo packProgram (n + 1)
      (pcfg .start (.sp d) bs o cs
        (Function.update E d ((encNat n).map WSym.tok ++ WSym.sep :: R)))
      (pcfg .start (spCont d) bs o cs (Function.update E d R)) := by
  intro n
  induction n with
  | zero => exact RunsTo.one (step_sp_s d bs o cs E R)
  | succ n ih =>
    have hu : (encNat (n + 1)).map WSym.tok ++ WSym.sep :: R
        = WSym.tok .u :: ((encNat n).map WSym.tok ++ WSym.sep :: R) := by
      simp [encNat, List.replicate_succ]
    rw [hu]
    exact RunsTo.cast (RunsTo.trans (RunsTo.one (step_sp_u d bs o cs E _)) ih) (by omega)

/-- **The length-prefixed list writer.** From a list's echo — its encoding reversed — to its
records on `d`, in order, the prefix stripped, at the next field's entry. Any element encoding
`body` whose split is `store` will do. -/
theorem write_run (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym)
    (n : Nat) (body : List Tok) (store : List WSym) (hbody : splitToks body = store) :
    RunsTo packProgram (writeCost (encNat n ++ body).length n)
      (pcfg .start (.cv d) bs (tokensBits (encNat n ++ body)).reverse cs E)
      (pcfg .start (spCont d) bs [] cs (Function.update E d (store ++ E d))) := by
  have h1 := cv_run d (.cv d) (.sp d) rfl bs cs (encNat n ++ body) [] E
  rw [List.append_nil] at h1
  have h2 := RunsTo.one (step_cv_nil d (.cv d) (.sp d) rfl bs cs
    (Function.update E d (splitToks (encNat n ++ body) ++ E d)))
  have h3 := sp_run d bs [] cs E (store ++ E d) n
  rw [splitToks_encNat, hbody, List.append_assoc, List.cons_append] at h1 h2
  exact RunsTo.trans (RunsTo.trans h1 h2) h3

/-! ## The two phases -/

theorem states_phase {bs bs₁ : List Bool} {xs : List (Nat ⊕ Nat)}
    (h : decListB specState bs = some (xs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costStateB xs + writeCost (encListWith encState xs).length xs.length)
      (pcfg .start packEntry bs [] noCtr E)
      (pcfg .start (.q (.lst .letters .l1)) bs₁ [] noCtr
        (Function.update E .decl (stateStore xs ++ E .decl))) := by
  have r := (fPStates_valid gHalt (fun _ => rfl)).run xs bs bs₁ [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (costListB costStateB xs) (pcfg .start packEntry bs [] noCtr E)
    (pcfg .start (.cv .decl) bs₁ (encListB encStateB xs).reverse noCtr E) at p
  rw [encListB_states] at p
  exact RunsTo.trans p
    (write_run .decl bs₁ noCtr E xs.length _ _ (splitToks_states xs))

theorem letters_phase {bs bs₁ : List Bool} {cs : List Nat}
    (h : decListB specNum bs = some (cs, bs₁)) (E : Dst → List WSym) :
    RunsTo packProgram
      (costListB costNum cs + writeCost (encListWith encNat cs).length cs.length)
      (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .rules .l1)) bs₁ [] noCtr
        (Function.update E .letr (letterStore cs ++ E .letr))) := by
  have r := (fPLetters_valid gHalt (fun _ => rfl)).run cs bs bs₁ [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (costListB costNum cs)
    (pcfg .start (.q (.lst .letters .l1)) bs [] noCtr E)
    (pcfg .start (.cv .letr) bs₁ (encListB encNum cs).reverse noCtr E) at p
  rw [encListB_letters] at p
  exact RunsTo.trans p
    (write_run .letr bs₁ noCtr E cs.length _ _ (splitToks_letters cs))

theorem recs_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    Function.update (Function.update noRec .decl (stateStore xs ++ noRec .decl)) .letr
        (letterStore cs ++ Function.update noRec .decl (stateStore xs ++ noRec .decl) .letr)
      = recs xs cs := by
  funext d
  cases d <;> simp [recs, noRec, Function.update]

theorem specHead_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    ∃ bs₁, decListB specState bs = some (xs, bs₁) ∧
      decListB specNum bs₁ = some (cs, rest) := by
  unfold specHead prodSpec at h
  cases h₁ : decListB specState bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xs', bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : decListB specNum bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨cs', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

theorem pack_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    (h : specHead bs = some ((xs, cs), rest)) :
    RunsTo packProgram (packCost xs cs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) rest [] noCtr (recs xs cs)) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead_some h
  have r := RunsTo.trans (states_phase h₁ noRec) (letters_phase h₂ _)
  rw [recs_eq] at r
  exact r

/-! ## On canonical tokens -/

theorem decNat_encNat (n : Nat) (ts : List Tok) : decNat (encNat n ++ ts) = some (n, ts) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by simp [encNat, List.replicate_succ]
    rw [hu, List.cons_append, decNat, ih]
    rfl

theorem decState_encState (x : Nat ⊕ Nat) (ts : List Tok) :
    decState (encState x ++ ts) = some (x, ts) := by
  cases x with
  | inl i => rw [encState, List.cons_append, decState, decNat_encNat]; rfl
  | inr j => rw [encState, List.cons_append, decState, decNat_encNat]; rfl

theorem decListWith_encListWith {α : Type} (d : List Tok → Option (α × List Tok))
    (e : α → List Tok) (hd : ∀ a ts, d (e a ++ ts) = some (a, ts)) (xs : List α)
    (ts : List Tok) : decListWith d (encListWith e xs ++ ts) = some (xs, ts) := by
  unfold decListWith encListWith
  rw [List.append_assoc, decNat_encNat]
  show decCount d xs.length (xs.flatMap e ++ ts) = some (xs, ts)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, decCount, hd]
    simp only [ih]

theorem specHead_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    specHead (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
      = some ((xs, cs), tokensBits ts) := by
  unfold specHead prodSpec
  rw [agree_list agree_state, decListWith_encListWith _ _ decState_encState]
  simp only [Option.map_some]
  rw [agree_list agree_num, decListWith_encListWith _ _ decNat_encNat]
  rfl

theorem pack_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (ts : List Tok) :
    RunsTo packProgram (packCost xs cs)
      (pcfg .start packEntry (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++ ts)))
        [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits ts) [] noCtr (recs xs cs)) :=
  pack_run (specHead_tokens xs cs ts)

theorem pack_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters)
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) := by
  have he : encQuery q
      = encListWith encState q.states ++ (encListWith encNat q.letters ++ tailToks q) := by
    simp [encQuery, tailToks, List.append_assoc]
  rw [he]
  exact pack_tokens q.states q.letters (tailToks q)

theorem bitsToken_sound : ∀ (bs : List Bool) (ts : List Tok), bitsToken bs = some ts →
    bs = tokensBits ts := by
  intro bs
  induction bs using bitsToken.induct with
  | case1 => intro ts h; cases h; rfl
  | case2 bs ih | case3 bs ih | case4 bs ih | case5 bs ih =>
    intro ts h
    simp only [bitsToken, Option.map_eq_some_iff] at h
    obtain ⟨ts', h', rfl⟩ := h
    rw [ih ts' h']
    rfl
  | case6 b => intro ts h; simp [bitsToken] at h

theorem rawQuery_bits {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    bs = tokensBits (encQuery q) := by
  unfold rawQuery at h
  cases hb : bitsToken bs with
  | none => rw [hb] at h; cases h
  | some ts =>
    rw [hb] at h
    rw [bitsToken_sound bs ts hb, decQuery_sound ts q h]

theorem pack_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
        (recs q.states q.letters)) := by
  rw [rawQuery_bits h]
  exact pack_encQuery q

theorem pack_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .rules .l1)) (tokensBits (tailToks q)) [] noCtr
          (recs q.states q.letters)) ∧
      frame = recs q.states q.letters .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: ((encListWith encRule q.system.rules).map WSym.tok ++ WSym.ssep
          :: (recs q.states q.letters .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack_rawQuery hq, rfl⟩

/-! ## Bounds and rejection -/

theorem writeCost_le {α : Type} (e : α → List Tok) (xs : List α) :
    writeCost (encListWith e xs).length xs.length ≤ 2 * (encListWith e xs).length + 1 := by
  have := length_encListWith e xs
  unfold writeCost
  omega

theorem states_cost_le (xs : List (Nat ⊕ Nat)) :
    costListB costStateB xs + writeCost (encListWith encState xs).length xs.length
      ≤ 3 * (tokensBits (encListWith encState xs)).length + 1 := by
  have h1 := (fPStates_valid gHalt (fun _ => rfl)).cost_le xs
  change costListB costStateB xs ≤ 2 * (encListB encStateB xs).length at h1
  rw [encListB_states, length_tokensBits] at h1
  have h2 := writeCost_le encState xs
  rw [length_tokensBits]
  omega

theorem letters_cost_le (cs : List Nat) :
    costListB costNum cs + writeCost (encListWith encNat cs).length cs.length
      ≤ 3 * (tokensBits (encListWith encNat cs)).length + 1 := by
  have h1 := (fPLetters_valid gHalt (fun _ => rfl)).cost_le cs
  change costListB costNum cs ≤ 2 * (encListB encNum cs).length at h1
  rw [encListB_letters, length_tokensBits] at h1
  have h2 := writeCost_le encNat cs
  rw [length_tokensBits]
  omega

theorem packCost_le (xs : List (Nat ⊕ Nat)) (cs : List Nat) :
    packCost xs cs
      ≤ 3 * (tokensBits (encListWith encState xs ++ encListWith encNat cs)).length + 2 := by
  have h1 := states_cost_le xs
  have h2 := letters_cost_le cs
  rw [tokensBits_append, List.length_append]
  unfold packCost
  omega

theorem pack_reject {bs : List Bool} (h : specHead bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 3 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : decListB specState bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPStates_valid gStay (fun _ => rfl)).rej bs [] noCtr h₁ (fun _ _ => rfl)
    exact ⟨j, bs', o', cs', noRec, by omega, runs_halted embeds_gStay gStay_off noRec hr rfl⟩
  | some p =>
    obtain ⟨xs, bs₁⟩ := p
    have h₂ : decListB specNum bs₁ = none := by
      unfold specHead prodSpec at h
      rw [h₁] at h
      cases h₂ : decListB specNum bs₁ with
      | none => rfl
      | some p' => simp [h₂] at h
    have hs := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs bs₁ h₁
    change bs = encListB encStateB xs ++ bs₁ at hs
    rw [encListB_states] at hs
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPLetters_valid gStay (fun _ => rfl)).rej bs₁ [] noCtr h₂ (fun _ _ => rfl)
    have p2 := runs_halted embeds_gStay gStay_off
      (Function.update noRec .decl (stateStore xs ++ noRec .decl)) hr rfl
    have hc := states_cost_le xs
    refine ⟨_, bs', o', cs', _, ?_, RunsTo.trans (states_phase h₁ noRec) p2⟩
    rw [hs, List.length_append]
    omega

theorem packer_initList (bs : List Bool) :
    Turing.initList packer bs = pcfg .start packEntry bs [] noCtr noRec := by
  show TM2.Cfg.mk (some packEntry) St.start ((Turing.initList packer bs).stk) = _
  refine congrArg (TM2.Cfg.mk (some packEntry) St.start) ?_
  funext k
  rcases k with (k | d)
  · cases k with
    | inp => rfl
    | out =>
      simp [Turing.initList, packer, extStk]
      rfl
    | ctr d =>
      simp [Turing.initList, packer, extStk]
      rfl
  · simp [Turing.initList, packer, extStk, noRec]

/-! ## The rule region -/

theorem step_tok (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (t : Tok) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs ((tokenBits t).reverse ++ o) cs E)
      = some (pcfg .start self bs o cs (Function.update E d (WSym.tok t :: E d))) := by
  cases t <;>
  · show some (TM2.stepAux (packProgram self) _ _) = _
    rw [hM]
    simp [tokStmt, popEcho, pushRec, TM2.stepAux, tokenBits, extStk_update_inl,
      extStk_update_inr, extStk_inl, extStk_inr, stks, upd_out, pcfg, extCfg, cfg]

theorem step_tok_nil (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start self bs [] cs E) = some (pcfg .start cont bs [] cs E) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  simp [tokStmt, popEcho, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg,
    extCfg, cfg]

theorem tok_loop (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) :
    ∀ (ts : List Tok) (o : List Bool) (E : Dst → List WSym),
      RunsTo packProgram ts.length (pcfg .start self bs ((tokensBits ts).reverse ++ o) cs E)
        (pcfg .start self bs o cs (Function.update E d (ts.map WSym.tok ++ E d))) := by
  intro ts
  induction ts with
  | nil =>
    intro o E
    simp only [tokensBits, List.flatMap_nil, List.reverse_nil, List.nil_append, List.map_nil]
    rw [Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons t ts ih =>
    intro o E
    have hb : (tokensBits (t :: ts)).reverse ++ o
        = (tokensBits ts).reverse ++ ((tokenBits t).reverse ++ o) := by
      rw [tokensBits_cons, List.reverse_append, List.append_assoc]
    rw [hb]
    have h2 := RunsTo.one (step_tok d self cont hM t bs o cs
      (Function.update E d (ts.map WSym.tok ++ E d)))
    rw [Function.update_idem, Function.update_self, ← List.cons_append,
      ← List.map_cons] at h2
    exact RunsTo.trans (ih _ E) h2

/-- **The plain token writer**: a token string's echo, back on `d` in order. -/
theorem tok_run (d : Dst) (self cont : PLbl) (hM : packProgram self = tokStmt d self cont)
    (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) (ts : List Tok) :
    RunsTo packProgram (ts.length + 1) (pcfg .start self bs (tokensBits ts).reverse cs E)
      (pcfg .start cont bs [] cs (Function.update E d (ts.map WSym.tok ++ E d))) := by
  have h1 := tok_loop d self cont hM bs cs ts [] E
  rw [List.append_nil] at h1
  exact RunsTo.trans h1 (RunsTo.one (step_tok_nil d self cont hM bs cs _))

theorem encListWith_map {α β : Type} (e : β → List Tok) (f : α → β) (xs : List α) :
    encListWith e (xs.map f) = encListWith (fun a => e (f a)) xs := by
  simp [encListWith, List.flatMap_map]

theorem fPTarget_enc (t : TargetTuple) : fPTarget.enc t = tokensBits (encTarget (toTarget t)) := by
  show encNum t.1 ++ encListB encNum t.2 = _
  rw [encListB_letters]
  simp [encTarget, toTarget, tokensBits_append, encNum, ListStage.numBits]

theorem fPRule_enc (r : RuleTuple) : fPRule.enc r = tokensBits (encRule (toRule r)) := by
  show encNum r.1 ++ (encNum r.2.1 ++ encListB fPTarget.enc r.2.2) = _
  rw [encListB_tokens _ _ fPTarget_enc]
  simp [encRule, toRule, tokensBits_append, encNum, ListStage.numBits, encListWith_map]

theorem fPRules_enc (rs : List RuleTuple) :
    fPRules.enc rs = tokensBits (encListWith encRule (rs.map toRule)) := by
  show encListB fPRule.enc rs = _
  rw [encListB_tokens _ _ fPRule_enc, encListWith_map]

/-- **The rule region, from the rule list's entry.** -/
theorem rules_phase {bs rest : List Bool} {rs : List RuleTuple}
    (h : specRules bs = some (rs, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (ruleCost rs) (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr
        (Function.update E .rule (ruleRegion (rs.map toRule) ++ E .rule))) := by
  have r := (fPRules_valid gHalt (fun _ => rfl)).run rs bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPRules.cost rs)
    (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
    (pcfg .start .tk rest (fPRules.enc rs).reverse noCtr E) at p
  rw [fPRules_enc] at p
  exact RunsTo.trans p (tok_run .rule .tk _ rfl rest noCtr E _)

/-- Malformed, odd or truncated rule lists reject inside the list. -/
theorem rules_reject {bs : List Bool} (h : specRules bs = none) (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
      j ≤ 2 * bs.length + 2 ∧
        RunsTo packProgram j (pcfg .start (.q (.lst .rules .l1)) bs [] noCtr E)
          (phlt .reject bs' o' cs' E) := by
  obtain ⟨j, bs', o', cs', hj, hr⟩ :=
    (fPRules_valid gStay (fun _ => rfl)).rej bs [] noCtr h (fun _ _ => rfl)
  exact ⟨j, bs', o', cs', hj, runs_halted embeds_gStay gStay_off E hr rfl⟩

theorem ruleCost_le (rs : List RuleTuple) :
    ruleCost rs ≤ 3 * (tokensBits (encListWith encRule (rs.map toRule))).length + 1 := by
  have h1 := (fPRules_valid gHalt (fun _ => rfl)).cost_le rs
  rw [fPRules_enc, length_tokensBits] at h1
  unfold ruleCost
  rw [length_tokensBits]
  omega

theorem recs3_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat)) :
    Function.update (recs xs cs) .rule (ruleRegion rules ++ recs xs cs .rule)
      = recs3 xs cs rules := by
  funext d
  cases d <;> simp [recs, recs3, Function.update]

theorem specHead3_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} (h : specHead3 bs = some (((xs, cs), rs), rest)) :
    ∃ bs₁, specHead bs = some ((xs, cs), bs₁) ∧ specRules bs₁ = some (rs, rest) := by
  unfold specHead3 prodSpec at h
  cases h₁ : specHead bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xc, bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : specRules bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨rs', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

/-- **Declarations, letters and rules, from raw bits**: one exact run to the edge list's entry,
the declarations and letters preserved, the rule region written, the edges' bits unread. -/
theorem pack3_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} (h : specHead3 bs = some (((xs, cs), rs), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) rest [] noCtr (recs3 xs cs (rs.map toRule))) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead3_some h
  have r := RunsTo.trans (pack_run h₁) (rules_phase h₂ _)
  rw [recs3_eq] at r
  exact r

theorem decListWith_encListWith_map {α β : Type} (d : List Tok → Option (β × List Tok))
    (e : α → List Tok) (f : α → β) (hd : ∀ a ts, d (e a ++ ts) = some (f a, ts))
    (xs : List α) (ts : List Tok) :
    decListWith d (encListWith e xs ++ ts) = some (xs.map f, ts) := by
  unfold decListWith encListWith
  rw [List.append_assoc, decNat_encNat]
  show decCount d xs.length (xs.flatMap e ++ ts) = some (xs.map f, ts)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.length_cons, decCount, hd]
    simp only [ih, List.map_cons]

theorem decTargetD_encTarget (t : Target Nat Nat) (ts : List Tok) :
    decTargetD (encTarget t ++ ts) = some ((t.location, t.push), ts) := by
  unfold decTargetD prodD encTarget
  rw [List.append_assoc, decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ id decNat_encNat, List.map_id]

theorem decRuleD_encRule (r : Rule Nat Nat) (ts : List Tok) :
    decRuleD (encRule r ++ ts) = some (ruleTuple r, ts) := by
  unfold decRuleD prodD encRule
  rw [List.append_assoc, List.append_assoc, decNat_encNat]
  simp only
  rw [decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ _ decTargetD_encTarget]
  rfl

theorem specRules_tokens (rules : List (Rule Nat Nat)) (ts : List Tok) :
    specRules (tokensBits (encListWith encRule rules ++ ts))
      = some (rules.map ruleTuple, tokensBits ts) := by
  have h := agree_list agree_rule (encListWith encRule rules ++ ts)
  change specRules _ = _ at h
  rw [h, decListWith_encListWith_map _ _ _ decRuleD_encRule]
  rfl

theorem toRule_ruleTuple (rules : List (Rule Nat Nat)) :
    (rules.map ruleTuple).map toRule = rules := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id rules]
  apply List.map_congr_left
  intro r _
  obtain ⟨src, pop, tgts⟩ := r
  simp only [Function.comp, ruleTuple, toRule, List.map_map, id]
  congr 1
  conv_rhs => rw [← List.map_id tgts]
  apply List.map_congr_left
  intro t _
  rfl

theorem specHead3_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (ts : List Tok) :
    specHead3 (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++
        (encListWith encRule rules ++ ts))))
      = some (((xs, cs), rules.map ruleTuple), tokensBits ts) := by
  unfold specHead3 prodSpec
  rw [specHead_tokens]
  simp only
  rw [specRules_tokens]

theorem encQuery_split3 (q : Query) :
    encQuery q = encListWith encState q.states ++ (encListWith encNat q.letters ++
      (encListWith encRule q.rules ++ edgeTailToks q)) := by
  simp [encQuery, edgeTailToks, List.append_assoc]

theorem pack3_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) := by
  have r := pack3_run (specHead3_tokens q.states q.letters q.rules (edgeTailToks q))
  rw [toRule_ruleTuple, ← encQuery_split3] at r
  exact r

theorem pack3_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
        (recs3 q.states q.letters q.rules)) := by
  rw [rawQuery_bits h]
  exact pack3_encQuery q

theorem pack3_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start (.q (.lst .edges .l1)) (tokensBits (edgeTailToks q)) [] noCtr
          (recs3 q.states q.letters q.rules)) ∧
      frame = recs3 q.states q.letters q.rules .decl ++ WSym.ssep :: (edgeStore q.automaton.edges
        ++ WSym.ssep :: (recs3 q.states q.letters q.rules .rule ++ WSym.ssep
          :: (recs3 q.states q.letters q.rules .letr ++ WSym.ssep :: (WSym.vmark
            :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
              :: (stateStore [q.queryState] ++ WSym.ssep
                :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack3_rawQuery hq, rfl⟩

/-- **Malformed declarations, letters or rules reject.** -/
theorem pack3_reject {bs : List Bool} (h : specHead3 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead bs with
  | none =>
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := pack_reject h₁
    exact ⟨j, bs', o', cs', E', by omega, hr⟩
  | some p =>
    obtain ⟨⟨xs, cs⟩, bs₁⟩ := p
    have h₂ : specRules bs₁ = none := by
      unfold specHead3 prodSpec at h
      rw [h₁] at h
      cases h₂ : specRules bs₁ with
      | none => rfl
      | some p' => simp [h₂] at h
    obtain ⟨b₁, hs, hl⟩ := specHead_some h₁
    have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
    have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ bs₁ hl
    change bs = encListB encStateB xs ++ b₁ at e1
    change b₁ = encListB encNum cs ++ bs₁ at e2
    rw [encListB_states] at e1
    rw [encListB_letters] at e2
    obtain ⟨j, bs', o', cs', hj, hr⟩ := rules_reject h₂ (recs xs cs)
    have hc := packCost_le xs cs
    refine ⟨_, bs', o', cs', _, ?_, RunsTo.trans (pack_run (bs := bs) (rest := bs₁) ?_) hr⟩
    · rw [e1, e2, List.length_append, List.length_append]
      rw [tokensBits_append, List.length_append] at hc
      omega
    · exact h₁

/-! ## The edge list

The edge list's count, its loop, and its exit are re-routed, so it is not one `listF` field:
the loop below is proved by induction, and each edge's own run is #7500's. -/

abbrev Δw : Dst → Type := fun _ => WSym

theorem upd_ctr (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (d : Ctr)
    (v : List Unit) :
    Function.update (stks bs o cs) (Stk.ctr d) v = stks bs o (Function.update cs d v) := by
  funext k
  cases k with
  | inp => rw [Function.update_of_ne (by simp)]; rfl
  | out => rw [Function.update_of_ne (by simp)]; rfl
  | ctr d' =>
    by_cases h : d' = d
    · subst h
      rw [Function.update_self]
      show v = Function.update cs d' v d'
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show cs d' = Function.update cs d v d'
      rw [Function.update_of_ne h]

theorem upd_inp (bs bs' : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.inp bs' = stks bs' o cs := by
  funext k
  cases k with
  | inp => rw [Function.update_self]; rfl
  | out => rw [Function.update_of_ne (by simp)]; rfl
  | ctr d => rw [Function.update_of_ne (by simp)]; rfl

section Kernels

variable {L next again cont el : PLbl} {d : Ctr}

theorem step_pf_cons (h : packProgram L = extStmt Δw (pairFirst next)) (s : St) (b : Bool)
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s L (b :: bs) o cs E)
      = some (pcfg (.got b) next bs (b :: o) cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [pairFirst, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, pcfg, extCfg, cfg]

theorem step_pf_nil (h : packProgram L = extStmt Δw (pairFirst next)) (s : St)
    (o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s L [] o cs E) = some (phlt .reject [] o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [pairFirst, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp,
    phlt, extCfg, hlt, cfg]

theorem step_nsc_ff (h : packProgram L = extStmt Δw (numSecondCtr d again cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got false) L (false :: bs) o cs E)
      = some (pcfg .start again bs (false :: o) (Function.update cs d (() :: cs d)) E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, upd_ctr, pcfg, extCfg, cfg]

theorem step_nsc_ft (h : packProgram L = extStmt Δw (numSecondCtr d again cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got false) L (true :: bs) o cs E)
      = some (pcfg .start cont bs (true :: o) cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out,
    upd_inp, pcfg, extCfg, cfg]

theorem step_nsc_true (h : packProgram L = extStmt Δw (numSecondCtr d again cont)) (b : Bool)
    (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got true) L (b :: bs) o cs E)
      = some (phlt .reject bs o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  cases b <;> simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks,
    upd_inp, phlt, extCfg, hlt, cfg]

theorem step_nsc_nil (h : packProgram L = extStmt Δw (numSecondCtr d again cont)) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg (.got b) L [] o cs E) = some (phlt .reject [] o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  cases b <;> simp [numSecondCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks,
    upd_inp, phlt, extCfg, hlt, cfg]

theorem step_loop_cons (h : packProgram L = extStmt Δw (loopCtr d el cont)) (t : List Unit)
    (bs o : List Bool) (cs : Ctr → List Unit) (hc : cs d = () :: t) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start L bs o cs E)
      = some (pcfg .start el bs o (Function.update cs d t) E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  simp [loopCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_ctr, hc,
    pcfg, extCfg, cfg]

theorem step_loop_nil (h : packProgram L = extStmt Δw (loopCtr d el cont))
    (bs o : List Bool) (cs : Ctr → List Unit) (hc : cs d = []) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start L bs o cs E) = some (pcfg .start cont bs o cs E) := by
  show some (TM2.stepAux (packProgram L) _ _) = _
  rw [h]
  have hu : Function.update cs d [] = cs := by rw [← hc, Function.update_eq_self]
  simp [loopCtr, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_ctr, hc, hu,
    pcfg, extCfg, cfg]

end Kernels

def eL1 : PLbl := .q (.lst .edges .l1)
def eL2 : PLbl := .q (.lst .edges .l2)
def eLoop : PLbl := .q (.lst .edges .loop)
def fL1 : PLbl := .q (.lst .final .l1)

theorem h_eL1 : packProgram eL1 = extStmt Δw (pairFirst eL2) := rfl
theorem h_eL2 : packProgram eL2 = extStmt Δw (numSecondCtr .c0 eL1 .ez) := rfl
theorem h_eLoop : packProgram eLoop = extStmt Δw (loopCtr .c0 (.q (.tag .es .p1)) .ef) := rfl

theorem encNum_succ (n : Nat) : encNum (n + 1) = false :: false :: encNum n := by
  simp [encNum, ListStage.numBits, encNat, List.replicate_succ, tokensBits, tokenBits]

/-- **The edge list's count**, read by #7500's kernels on `c0`, exiting to the echo drop. -/
theorem prefix_run (bs : List Bool) (E : Dst → List WSym) :
    ∀ (n : Nat) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo packProgram (2 * n + 2) (pcfg .start eL1 (encNum n ++ bs) o cs E)
        (pcfg .start .ez bs ((encNum n).reverse ++ o)
          (Function.update cs .c0 (List.replicate n () ++ cs .c0)) E) := by
  intro n
  induction n with
  | zero =>
    intro o cs
    have h1 := step_pf_cons h_eL1 .start false (true :: bs) o cs E
    have h2 := step_nsc_ft h_eL2 bs (false :: o) cs E
    have hu : Function.update cs .c0 (List.replicate 0 () ++ cs .c0) = cs := by
      simp [Function.update_eq_self]
    rw [hu, show encNum 0 ++ bs = false :: true :: bs from rfl]
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) rfl
  | succ n ih =>
    intro o cs
    have h1 := step_pf_cons h_eL1 .start false (false :: (encNum n ++ bs)) o cs E
    have h2 := step_nsc_ff h_eL2 (encNum n ++ bs) (false :: o) cs E
    have h3 := ih (false :: false :: o) (Function.update cs .c0 (() :: cs .c0))
    rw [Function.update_idem, Function.update_self] at h3
    have he : (encNum n).reverse ++ false :: false :: o = (encNum (n + 1)).reverse ++ o := by
      simp [encNum_succ]
    have hr : List.replicate n () ++ () :: cs .c0 = List.replicate (n + 1) () ++ cs .c0 := by
      simp [List.replicate_succ']
    rw [he, hr] at h3
    rw [encNum_succ, List.cons_append, List.cons_append]
    exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) h3)
      (by omega)

/-- A count that does not parse — odd, truncated, or a leading `1` — rejects at once. -/
theorem prefix_reject (E : Dst → List WSym) :
    ∀ (bs o : List Bool) (cs : Ctr → List Unit), Stage.decNatBits bs = none →
      ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
        j ≤ bs.length + 1 ∧
          RunsTo packProgram j (pcfg .start eL1 bs o cs E) (phlt .reject bs' o' cs' E) := by
  intro bs
  induction bs using Stage.decNatBits.induct with
  | case1 bs ih =>
    intro o cs h
    simp only [Stage.decNatBits, Option.map_eq_none_iff] at h
    obtain ⟨j, bs', o', cs', hj, hr⟩ := ih (false :: false :: o)
      (Function.update cs .c0 (() :: cs .c0)) h
    have h1 := step_pf_cons h_eL1 .start false (false :: bs) o cs E
    have h2 := step_nsc_ff h_eL2 bs (false :: o) cs E
    refine ⟨2 + j, bs', o', cs', by simp; omega, ?_⟩
    exact RunsTo.trans (RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)) hr
  | case2 bs => intro o cs h; simp [Stage.decNatBits] at h
  | case3 b bs =>
    intro o cs _
    have h1 := step_pf_cons h_eL1 .start true (b :: bs) o cs E
    have h2 := step_nsc_true h_eL2 b bs (true :: o) cs E
    exact ⟨2, bs, true :: o, cs, by simp, RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)⟩
  | case4 =>
    intro o cs _
    exact ⟨1, [], o, cs, by simp, RunsTo.one (step_pf_nil h_eL1 .start o cs E)⟩
  | case5 b =>
    intro o cs _
    have h1 := step_pf_cons h_eL1 .start b [] o cs E
    have h2 := step_nsc_nil h_eL2 b (b :: o) cs E
    exact ⟨2, [], b :: o, cs, by simp, RunsTo.trans (RunsTo.one h1) (RunsTo.one h2)⟩

theorem step_drop_cons (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start .ez bs (b :: o) cs E)
      = some (pcfg .start .ez bs o cs E) := by
  show some (TM2.stepAux (dropStmt _ _) _ _) = _
  simp [dropStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg, extCfg, cfg]

theorem step_drop_nil (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start .ez bs [] cs E) = some (pcfg .start eLoop bs [] cs E) := by
  show some (TM2.stepAux (dropStmt _ _) _ _) = _
  simp [dropStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg, extCfg, cfg,
    eLoop]

/-- **The count's echo, dropped**: `edgeStore` carries no count. -/
theorem drop_run (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    ∀ o : List Bool, RunsTo packProgram (o.length + 1) (pcfg .start .ez bs o cs E)
      (pcfg .start eLoop bs [] cs E) := by
  intro o
  induction o with
  | nil => exact RunsTo.one (step_drop_nil bs cs E)
  | cons b o ih =>
    exact RunsTo.cast (RunsTo.trans (RunsTo.one (step_drop_cons b bs o cs E)) ih) (by simp; omega)

/-! ### Record transfer -/

theorem plain_tok (t : Tok) : Plain (.tok t) := ⟨t, Or.inl rfl⟩

theorem plain_sep : Plain .sep := ⟨.u, Or.inr rfl⟩

theorem stSym_symSt {x : WSym} (h : Plain x) : stSym (symSt (some x)) = x := by
  obtain ⟨t, rfl | rfl⟩ := h
  · cases t <;> rfl
  · rfl

theorem symSt_ne {x : WSym} (h : Plain x) : (symSt (some x) == St.reject) = false := by
  obtain ⟨t, rfl | rfl⟩ := h
  · cases t <;> rfl
  · rfl

theorem step_xfer (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (x : WSym)
    (hx : Plain x) (xs : List WSym) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) (hE : E src = x :: xs) :
    TM2.step packProgram (pcfg .start self bs o cs E)
      = some (pcfg .start self bs o cs
          (Function.update (Function.update E src xs) dst (x :: E dst))) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  show some (TM2.stepAux (xferStmt src dst self fin) .start (extStk (stks bs o cs) E)) = _
  simp only [xferStmt, TM2.stepAux, extStk_inr, hE, List.head?_cons, List.tail_cons,
    extStk_update_inr, symSt_ne hx, Bool.cond_false, stSym_symSt hx]
  rw [Function.update_of_ne hsd.symm]
  rfl

theorem update_two (E : Dst → List WSym) (src dst : Dst) (hsd : src ≠ dst)
    (xs ys : List WSym) (x : WSym) (D : List WSym) :
    Function.update (Function.update (Function.update (Function.update E src xs) dst (x :: D))
        src []) dst ys
      = Function.update (Function.update E src []) dst ys := by
  funext k
  by_cases h1 : k = dst
  · subst h1; simp
  · by_cases h2 : k = src
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **The transfer**: a plain record stack moved onto another, reversed. -/
theorem xfer_run (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (hsd : src ≠ dst) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    ∀ (xs : List WSym) (E : Dst → List WSym), (∀ x ∈ xs, Plain x) → E src = xs →
      RunsTo packProgram xs.length (pcfg .start self bs o cs E)
        (pcfg .start self bs o cs
          (Function.update (Function.update E src []) dst (xs.reverse ++ E dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro E _ hE
    simp only [List.reverse_nil, List.nil_append, List.length_nil]
    rw [← hE, Function.update_eq_self, Function.update_eq_self]
    exact RunsTo.refl _ _
  | cons x xs ih =>
    intro E hp hE
    have h1 := step_xfer src dst self fin hM hsd x (hp x (by simp)) xs bs o cs E hE
    have hE1 : (Function.update (Function.update E src xs) dst (x :: E dst)) src = xs := by
      rw [Function.update_of_ne hsd, Function.update_self]
    have h2 := ih _ (fun y hy => hp y (by simp [hy])) hE1
    rw [Function.update_self, update_two E src dst hsd] at h2
    have he : xs.reverse ++ x :: E dst = (x :: xs).reverse ++ E dst := by simp
    rw [he] at h2
    exact RunsTo.cast (RunsTo.trans (RunsTo.one h1) h2) (by simp; omega)

theorem step_xfer_end (src dst : Dst) (self : PLbl) (fin : TM2.Stmt palph PLbl St)
    (hM : packProgram self = xferStmt src dst self fin) (bs o : List Bool)
    (cs : Ctr → List Unit) (E : Dst → List WSym) (hE : E src = []) :
    TM2.step packProgram (pcfg .start self bs o cs E)
      = some (TM2.stepAux fin .reject (extStk (stks bs o cs) E)) := by
  show some (TM2.stepAux (packProgram self) _ _) = _
  rw [hM]
  show some (TM2.stepAux (xferStmt src dst self fin) .start (extStk (stks bs o cs) E)) = _
  simp only [xferStmt, TM2.stepAux, extStk_inr, hE, List.head?_nil, List.tail_nil,
    extStk_update_inr]
  rw [← hE, Function.update_eq_self]
  rfl

theorem tokens_plain (ts : List Tok) : ∀ x ∈ ts.map WSym.tok, Plain x := by
  intro x hx
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
  exact plain_tok t

theorem storeSyms_plain (rs : List (List Tok)) : ∀ x ∈ storeSyms rs, Plain x := by
  intro x hx
  simp only [storeSyms, List.mem_flatMap, recSyms, List.mem_append, List.mem_map,
    List.mem_singleton] at hx
  obtain ⟨_, _, ⟨t, _, rfl⟩ | rfl⟩ := hx
  · exact plain_tok t
  · exact plain_sep

/-! ### One whole edge -/

section EdgeField

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPESrc_valid : Valid M fPESrc :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .en .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .en .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .es .p1)) (PLbl.q (.tag .es .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPETgt_valid : Valid M fPETgt :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .etn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .etn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .ets .p1)) (PLbl.q (.tag .ets .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPEdge_valid : Valid M fPEdge :=
  prodF_valid _ (fPESrc_valid M hM) _ (prodF_valid _
    (unaryF_valid _ (PLbl.q (.num .ew .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (listF_valid fPETgt (fPETgt_valid M hM) .c1 (PLbl.q (.lst .etargets .l1))
      (PLbl.q (.lst .etargets .l2)) (PLbl.q (.lst .etargets .loop)) .ew (by rw [hM]; rfl)
      (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl) rfl) rfl

end EdgeField

theorem fPEdge_enc (e : EdgeTuple) : fPEdge.enc e = tokensBits (encEdge (toEdge e)) := by
  show encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2) = _
  rw [encListB_states, encStateB_tokens]
  simp [encEdge, toEdge, tokensBits_append, encNum, ListStage.numBits]

theorem length_encEdge (e : Saturation.Edge (Nat ⊕ Nat) Nat) : 2 ≤ (encEdge e).length := by
  obtain ⟨src, _, _⟩ := e
  cases src <;> simp [encEdge, encState, encNat] <;> omega

/-- **One edge, from the loop back to the loop**: the dispatch, #7500's run of the edge, its
echo onto scratch, scratch onto the accumulator, and the separator. -/
theorem edge_step {bs bs' : List Bool} {e : EdgeTuple} (h : fPEdge.spec bs = some (e, bs'))
    (t : List Unit) (cs : Ctr → List Unit) (hc0 : cs .c0 = () :: t) (hc1 : cs .c1 = [])
    (E : Dst → List WSym) (hE : E .tmp = []) :
    RunsTo packProgram (edgeStepCost e) (pcfg .start eLoop bs [] cs E)
      (pcfg .start eLoop bs' [] (Function.update cs .c0 t)
        (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc))) := by
  have s1 := RunsTo.one (step_loop_cons h_eLoop t bs [] cs hc0 E)
  have hc1' : Function.update cs .c0 t .c1 = [] := by
    rw [Function.update_of_ne (by decide)]; exact hc1
  have r := (fPEdge_valid gHalt (fun _ => rfl)).run e bs bs' [] (Function.update cs .c0 t) h
    (by
      intro d hd
      cases d <;> first | exact hc1' | simp [fPEdge, fPETgt, fPESrc, prodF, listF, tagF,
        unaryF, usesOr, usesAdd, usesNone] at hd)
  have s2 := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at s2
  change RunsTo packProgram (fPEdge.cost e)
    (pcfg .start (.q (.tag .es .p1)) bs [] (Function.update cs .c0 t) E)
    (pcfg .start .ew bs' (fPEdge.enc e).reverse (Function.update cs .c0 t) E) at s2
  rw [fPEdge_enc] at s2
  have s3 := tok_run .tmp .ew .ex rfl bs' (Function.update cs .c0 t) E (encEdge (toEdge e))
  rw [hE, List.append_nil] at s3
  have s4 := xfer_run .tmp .acc .ex _ rfl (by decide) bs' [] (Function.update cs .c0 t)
    ((encEdge (toEdge e)).map WSym.tok)
    (Function.update E .tmp ((encEdge (toEdge e)).map WSym.tok)) (tokens_plain _)
    (Function.update_self _ _ _)
  have hE0 : Function.update E .tmp [] = E := by rw [← hE, Function.update_eq_self]
  rw [Function.update_idem, hE0, Function.update_of_ne (by decide : Dst.acc ≠ Dst.tmp)] at s4
  have s5 := RunsTo.one (step_xfer_end .tmp .acc .ex _ rfl bs' [] (Function.update cs .c0 t)
    (Function.update E .acc (((encEdge (toEdge e)).map WSym.tok).reverse ++ E .acc))
    (by rw [Function.update_of_ne (by decide)]; exact hE))
  have hfin : TM2.stepAux
      (pushRec .acc .sep (.load (fun _ => .start) (.goto fun _ => .q (.lst .edges .loop))))
      St.reject (extStk (stks bs' [] (Function.update cs .c0 t))
        (Function.update E .acc (((encEdge (toEdge e)).map WSym.tok).reverse ++ E .acc)))
      = pcfg .start eLoop bs' [] (Function.update cs .c0 t)
        (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) := by
    simp [pushRec, TM2.stepAux, extStk_update_inr, extStk_inr, pcfg, extCfg, cfg, eLoop,
      recSyms]
  rw [hfin] at s5
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4) s5)
    (by simp [edgeStepCost]; omega)

/-- **The loop over the edges**: the accumulator gathers the records, reversed. -/
theorem loop_run :
    ∀ (n : Nat) (bs rest : List Bool) (es : List EdgeTuple) (cs : Ctr → List Unit)
      (E : Dst → List WSym), decCountB fPEdge.spec n bs = some (es, rest) →
      cs .c0 = List.replicate n () → cs .c1 = [] → E .tmp = [] →
      RunsTo packProgram (edgeLoopCost es) (pcfg .start eLoop bs [] cs E)
        (pcfg .start eLoop rest [] (Function.update cs .c0 [])
          (Function.update E .acc
            ((storeSyms ((es.map toEdge).map encEdge)).reverse ++ E .acc))) := by
  intro n
  induction n with
  | zero =>
    intro bs rest es cs E h hc0 _ _
    simp only [decCountB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.replicate_zero] at hc0
    rw [← hc0, Function.update_eq_self]
    simp only [List.map_nil, storeSyms, List.flatMap_nil, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    exact RunsTo.refl _ _
  | succ n ih =>
    intro bs rest es cs E h hc0 hc1 hE
    simp only [decCountB] at h
    cases hD : fPEdge.spec bs with
    | none => rw [hD] at h; cases h
    | some p =>
      obtain ⟨e, bs₁⟩ := p
      rw [hD] at h
      cases hC : decCountB fPEdge.spec n bs₁ with
      | none => simp only [hC] at h; cases h
      | some p' =>
        obtain ⟨es', rest'⟩ := p'
        simp only [hC, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have s1 := edge_step hD (List.replicate n ()) cs (by rw [hc0]; rfl) hc1 E hE
        have s2 := ih bs₁ rest' es' (Function.update cs .c0 (List.replicate n ()))
          (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) hC
          (Function.update_self _ _ _)
          (by rw [Function.update_of_ne (by decide)]; exact hc1)
          (by rw [Function.update_of_ne (by decide)]; exact hE)
        rw [Function.update_idem, Function.update_idem, Function.update_self] at s2
        have he : (storeSyms ((es'.map toEdge).map encEdge)).reverse
            ++ ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)
            = (storeSyms (((e :: es').map toEdge).map encEdge)).reverse ++ E .acc := by
          simp [storeSyms, List.flatMap_cons, List.reverse_append, List.append_assoc]
        rw [he] at s2
        exact RunsTo.trans s1 s2

theorem edgeStore_map (es : List EdgeTuple) :
    storeSyms ((es.map toEdge).map encEdge) = edgeStore (es.map toEdge) := rfl

/-- **The edge region, from the rule tranche's exit**: one exact run to the final-state
field's entry, the edge records on their stack in input order — obligation lists exactly as
read, duplicates kept — every other record stack untouched, the unread bits retained. -/
theorem edges_phase {bs rest : List Bool} {es : List EdgeTuple}
    (h : specEdges bs = some (es, rest)) (E : Dst → List WSym) (hT : E .tmp = [])
    (hA : E .acc = []) :
    RunsTo packProgram (edgesCost es) (pcfg .start eL1 bs [] noCtr E)
      (pcfg .start fL1 rest [] noCtr
        (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge))) := by
  unfold specEdges decListB at h
  cases hn : Stage.decNatBits bs with
  | none => rw [hn] at h; cases h
  | some p =>
    obtain ⟨n, bs₁⟩ := p
    rw [hn] at h
    have hbs := specNum_sound bs n bs₁ hn
    have hlen := decCountB_length _ _ _ _ _ h
    subst hbs
    have s1 := prefix_run bs₁ E n [] noCtr
    rw [List.append_nil] at s1
    have s2 := drop_run bs₁ (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E
      (encNum n).reverse
    have s3 := loop_run n bs₁ rest es
      (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E h (by simp [noCtr])
      (by simp [noCtr]) hT
    rw [Function.update_idem, show Function.update noCtr Ctr.c0 [] = noCtr from
      Function.update_eq_self _ _, hA, List.append_nil] at s3
    have s4 := RunsTo.one (step_loop_nil h_eLoop rest [] noCtr rfl
      (Function.update E .acc (storeSyms ((es.map toEdge).map encEdge)).reverse))
    have s5 := xfer_run .acc .edge .ef _ rfl (by decide) rest [] noCtr
      (storeSyms ((es.map toEdge).map encEdge)).reverse
      (Function.update E .acc (storeSyms ((es.map toEdge).map encEdge)).reverse)
      (fun x hx => storeSyms_plain _ x (List.mem_reverse.mp hx)) (Function.update_self _ _ _)
    have hA0 : Function.update E .acc [] = E := by rw [← hA, Function.update_eq_self]
    rw [Function.update_idem, hA0, List.reverse_reverse,
      Function.update_of_ne (by decide : Dst.edge ≠ Dst.acc), edgeStore_map] at s5
    have s6 := RunsTo.one (step_xfer_end .acc .edge .ef _ rfl rest [] noCtr
      (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge))
      (by rw [Function.update_of_ne (by decide)]; exact hA))
    have hfin : TM2.stepAux (.load (fun _ => .start) (.goto fun _ => .q (.lst .final .l1)))
        St.reject (extStk (stks rest [] noCtr)
          (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge)))
        = pcfg .start fL1 rest [] noCtr
          (Function.update E .edge (edgeStore (es.map toEdge) ++ E .edge)) := rfl
    rw [hfin] at s6
    rw [List.length_reverse, length_encNum] at s2
    refine RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans s1 s2) s3) s4) s5) s6) ?_
    simp [edgesCost, hlen]
    omega

/-! ### Rejection and bounds -/

theorem edgeStepCost_le (e : EdgeTuple) : edgeStepCost e ≤ 4 * (fPEdge.enc e).length := by
  have h1 := (fPEdge_valid gHalt (fun _ => rfl)).cost_le e
  have h2 := length_encEdge (toEdge e)
  rw [fPEdge_enc, length_tokensBits] at h1 ⊢
  unfold edgeStepCost
  omega

theorem loop_reject :
    ∀ (n : Nat) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym),
      decCountB fPEdge.spec n bs = none → cs .c0 = List.replicate n () → cs .c1 = [] →
      E .tmp = [] →
      ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
        j ≤ 4 * bs.length + 3 ∧
          RunsTo packProgram j (pcfg .start eLoop bs [] cs E) (phlt .reject bs' o' cs' E') := by
  intro n
  induction n with
  | zero => intro bs cs E h; simp [decCountB] at h
  | succ n ih =>
    intro bs cs E h hc0 hc1 hE
    have hc0' : cs .c0 = () :: List.replicate n () := by rw [hc0]; rfl
    have hc1' : Function.update cs .c0 (List.replicate n ()) .c1 = [] := by
      rw [Function.update_of_ne (by decide)]; exact hc1
    have huses : ∀ d, fPEdge.uses d = true →
        Function.update cs .c0 (List.replicate n ()) d = [] := by
      intro d hd
      cases d <;> first | exact hc1' | simp [fPEdge, fPETgt, fPESrc, prodF, listF, tagF,
        unaryF, usesOr, usesAdd, usesNone] at hd
    simp only [decCountB] at h
    cases hD : fPEdge.spec bs with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hr⟩ :=
        (fPEdge_valid gStay (fun _ => rfl)).rej bs [] _ hD huses
      have s1 := RunsTo.one (step_loop_cons h_eLoop (List.replicate n ()) bs [] cs hc0' E)
      exact ⟨1 + j, bs', o', cs', E, by omega,
        RunsTo.trans s1 (runs_halted embeds_gStay gStay_off E hr rfl)⟩
    | some p =>
      obtain ⟨e, bs₁⟩ := p
      rw [hD] at h
      cases hC : decCountB fPEdge.spec n bs₁ with
      | some p' => simp [hC] at h
      | none =>
        have hs := (fPEdge_valid gHalt (fun _ => rfl)).sound e bs bs₁ hD
        have s1 := edge_step hD (List.replicate n ()) cs hc0' hc1 E hE
        obtain ⟨j, bs', o', cs', E', hj, hr⟩ := ih bs₁ _
          (Function.update E .acc ((recSyms (encEdge (toEdge e))).reverse ++ E .acc)) hC
          (Function.update_self _ _ _) hc1'
          (by rw [Function.update_of_ne (by decide)]; exact hE)
        have hc := edgeStepCost_le e
        refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans s1 hr⟩
        rw [hs, List.length_append]
        omega

/-- **Malformed, odd or truncated edge lists reject**: a count that does not parse at once,
an edge that does not parse inside #7500's run of it. -/
theorem edges_reject {bs : List Bool} (h : specEdges bs = none) (E : Dst → List WSym)
    (hT : E .tmp = []) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start eL1 bs [] noCtr E) (phlt .reject bs' o' cs' E') := by
  unfold specEdges decListB at h
  cases hn : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ := prefix_reject E bs [] noCtr hn
    exact ⟨j, bs', o', cs', E, by omega, hr⟩
  | some p =>
    obtain ⟨n, bs₁⟩ := p
    rw [hn] at h
    have hbs := specNum_sound bs n bs₁ hn
    subst hbs
    have s1 := prefix_run bs₁ E n [] noCtr
    rw [List.append_nil] at s1
    have s2 := drop_run bs₁ (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E
      (encNum n).reverse
    rw [List.length_reverse, length_encNum] at s2
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := loop_reject n bs₁
      (Function.update noCtr .c0 (List.replicate n () ++ noCtr .c0)) E h (by simp [noCtr])
      (by simp [noCtr]) hT
    refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans (RunsTo.trans s1 s2) hr⟩
    rw [List.length_append, length_encNum]
    omega

theorem length_edgeStore_cons (e : Saturation.Edge (Nat ⊕ Nat) Nat)
    (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edgeStore (e :: es)).length = (encEdge e).length + 1 + (edgeStore es).length := by
  simp [edgeStore, storeSyms, recSyms]
  omega

theorem edgeLoop_le : ∀ es : List EdgeTuple,
    edgeLoopCost es + (edgeStore (es.map toEdge)).length
      ≤ 8 * ((es.map toEdge).flatMap encEdge).length + 4 * es.length := by
  intro es
  induction es with
  | nil => simp [edgeLoopCost, edgeStore, storeSyms]
  | cons e es ih =>
    have h1 := (fPEdge_valid gHalt (fun _ => rfl)).cost_le e
    rw [fPEdge_enc, length_tokensBits] at h1
    simp only [edgeLoopCost, List.map_cons, length_edgeStore_cons, List.flatMap_cons,
      List.length_append, List.length_cons]
    unfold edgeStepCost
    omega

/-- **Linear**: at most four transitions per bit of the edge list. -/
theorem edgesCost_le (es : List EdgeTuple) :
    edgesCost es ≤ 4 * (tokensBits (encListWith encEdge (es.map toEdge))).length := by
  have h := edgeLoop_le es
  rw [length_tokensBits]
  simp only [encListWith, List.length_append, length_encNat, List.length_map]
  unfold edgesCost
  omega

/-! ### Composed, and against the grammar -/

theorem recs4_eq (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    Function.update (recs3 xs cs rules) .edge (edgeStore edges ++ recs3 xs cs rules .edge)
      = recs4 xs cs rules edges := by
  funext d
  cases d <;> simp [recs3, recs4, Function.update]

theorem specHead4_some {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    ∃ bs₁, specHead3 bs = some (((xs, cs), rs), bs₁) ∧
      specEdges bs₁ = some (es, rest) := by
  unfold specHead4 prodSpec at h
  cases h₁ : specHead3 bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨xr, bs₁⟩ := p
    rw [h₁] at h
    cases h₂ : specEdges bs₁ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨es', rest'⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨bs₁, rfl, h₂⟩

/-- **Declarations, letters, rules and edges, from raw bits**: one exact run to the final-state
field's entry. -/
theorem pack4_run {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    RunsTo packProgram (packCost xs cs + ruleCost rs + edgesCost es)
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start fL1 rest [] noCtr (recs4 xs cs (rs.map toRule) (es.map toEdge))) := by
  obtain ⟨bs₁, h₁, h₂⟩ := specHead4_some h
  have r := RunsTo.trans (pack3_run h₁) (edges_phase h₂ _ rfl rfl)
  rw [recs4_eq] at r
  exact r

theorem decEdgeD_encEdge (e : Saturation.Edge (Nat ⊕ Nat) Nat) (ts : List Tok) :
    decEdgeD (encEdge e ++ ts) = some (edgeTuple e, ts) := by
  unfold decEdgeD prodD encEdge
  rw [List.append_assoc, List.append_assoc, decState_encState]
  simp only
  rw [decNat_encNat]
  simp only
  rw [decListWith_encListWith_map _ _ id decState_encState, List.map_id]
  rfl

theorem specEdges_tokens (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (ts : List Tok) :
    specEdges (tokensBits (encListWith encEdge edges ++ ts))
      = some (edges.map edgeTuple, tokensBits ts) := by
  have h := agree_list agree_edge (encListWith encEdge edges ++ ts)
  change specEdges _ = _ at h
  rw [h, decListWith_encListWith_map _ _ _ decEdgeD_encEdge]
  rfl

theorem toEdge_edgeTuple (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edges.map edgeTuple).map toEdge = edges := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id edges]
  apply List.map_congr_left
  intro e _
  rfl

theorem specHead4_tokens (xs : List (Nat ⊕ Nat)) (cs : List Nat) (rules : List (Rule Nat Nat))
    (edges : List (Saturation.Edge (Nat ⊕ Nat) Nat)) (ts : List Tok) :
    specHead4 (tokensBits (encListWith encState xs ++ (encListWith encNat cs ++
        (encListWith encRule rules ++ (encListWith encEdge edges ++ ts)))))
      = some ((((xs, cs), rules.map ruleTuple), edges.map edgeTuple), tokensBits ts) := by
  unfold specHead4 prodSpec
  rw [specHead3_tokens]
  simp only
  rw [specEdges_tokens]

theorem encQuery_split4 (q : Query) :
    encQuery q = encListWith encState q.states ++ (encListWith encNat q.letters ++
      (encListWith encRule q.rules ++ (encListWith encEdge q.edges ++ finalTailToks q))) := by
  simp [encQuery, finalTailToks, List.append_assoc]

theorem pack4_encQuery (q : Query) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry (tokensBits (encQuery q)) [] noCtr noRec)
      (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) := by
  have r := pack4_run (specHead4_tokens q.states q.letters q.rules q.edges (finalTailToks q))
  rw [toRule_ruleTuple, toEdge_edgeTuple, ← encQuery_split4] at r
  exact r

theorem pack4_rawQuery {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
        + edgesCost (q.edges.map edgeTuple))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
        (recs4 q.states q.letters q.rules q.edges)) := by
  rw [rawQuery_bits h]
  exact pack4_encQuery q

theorem pack4_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (packCost q.states q.letters + ruleCost (q.rules.map ruleTuple)
          + edgesCost (q.edges.map edgeTuple))
        (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start fL1 (tokensBits (finalTailToks q)) [] noCtr
          (recs4 q.states q.letters q.rules q.edges)) ∧
      frame = recs4 q.states q.letters q.rules q.edges .decl ++ WSym.ssep
        :: (recs4 q.states q.letters q.rules q.edges .edge ++ WSym.ssep
          :: (recs4 q.states q.letters q.rules q.edges .rule ++ WSym.ssep
            :: (recs4 q.states q.letters q.rules q.edges .letr ++ WSym.ssep :: (WSym.vmark
              :: (wordSyms q.stack ++ WSym.ssep :: WSym.zmark
                :: (stateStore [q.queryState] ++ WSym.ssep
                  :: (stateStore q.automaton.final ++ WSym.ssep :: trailer))))))) := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack4_rawQuery hq, rfl⟩

/-- **Malformed declarations, letters, rules or edges reject**, within `4 * |bits| + 7`. -/
theorem pack4_reject {bs : List Bool} (h : specHead4 bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead3 bs with
  | none =>
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := pack3_reject h₁
    exact ⟨j, bs', o', cs', E', by omega, hr⟩
  | some p =>
    obtain ⟨⟨⟨xs, cs⟩, rs⟩, b₃⟩ := p
    have h₂ : specEdges b₃ = none := by
      unfold specHead4 prodSpec at h
      rw [h₁] at h
      cases h₂ : specEdges b₃ with
      | none => rfl
      | some p' => simp [h₂] at h
    obtain ⟨b₂, hh, hr3⟩ := specHead3_some h₁
    obtain ⟨b₁, hs, hl⟩ := specHead_some hh
    have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
    have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ b₂ hl
    have e3 := (fPRules_valid gHalt (fun _ => rfl)).sound rs b₂ b₃ hr3
    change bs = encListB encStateB xs ++ b₁ at e1
    change b₁ = encListB encNum cs ++ b₂ at e2
    rw [encListB_states] at e1
    rw [encListB_letters] at e2
    rw [fPRules_enc] at e3
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := edges_reject h₂ (recs3 xs cs (rs.map toRule)) rfl
    have hc1 := packCost_le xs cs
    have hc2 := ruleCost_le rs
    refine ⟨_, bs', o', cs', E', ?_, RunsTo.trans (pack3_run h₁) hr⟩
    rw [tokensBits_append, List.length_append] at hc1
    rw [e1, e2, e3]
    simp only [List.length_append]
    omega

/-! ## Finals, the queried state and the stack word -/

section TailFields

variable (M : PLbl → TM2.Stmt alph PLbl St) (hM : ∀ l, M (.q l) = qStmt l)
include hM

theorem fPFinals_valid : Valid M fPFinals :=
  listF_valid _ (tagF_valid _
      (unaryF_valid _ (PLbl.q (.num .fn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      _ (unaryF_valid _ (PLbl.q (.num .fn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
      (PLbl.q (.tag .fs .p1)) (PLbl.q (.tag .fs .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl))
    .c0 (PLbl.q (.lst .final .l1)) (PLbl.q (.lst .final .l2)) (PLbl.q (.lst .final .loop))
    (.cv .fin) (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

theorem fPRoot_valid : Valid M fPRoot :=
  tagF_valid _ (unaryF_valid _ (PLbl.q (.num .qn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    _ (unaryF_valid _ (PLbl.q (.num .qn .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    (PLbl.q (.tag .qs .p1)) (PLbl.q (.tag .qs .p2)) rfl (by rw [hM]; rfl) (by rw [hM]; rfl)

theorem fPWord_valid : Valid M fPWord :=
  listF_valid _ (unaryF_valid _ (PLbl.q (.num .ku .p2)) _ (by rw [hM]; rfl) (by rw [hM]; rfl))
    .c0 (PLbl.q (.lst .stack .l1)) (PLbl.q (.lst .stack .l2)) (PLbl.q (.lst .stack .loop)) .tw
    (by rw [hM]; rfl) (by rw [hM]; rfl) (by rw [hM]; rfl) rfl rfl

end TailFields

def qsL : PLbl := .q (.tag .qs .p1)
def wL1 : PLbl := .q (.lst .stack .l1)
def dnL : PLbl := .q .done

theorem fPRoot_enc (x : Nat ⊕ Nat) : fPRoot.enc x = tokensBits (encState x) :=
  encStateB_tokens x

theorem splitToks_root (x : Nat ⊕ Nat) : splitToks (encState x) = stateStore [x] := by
  have h := splitToks_states [x]
  simpa using h

/-- The final states, written as the declarations are. -/
theorem finals_phase {bs rest : List Bool} {fs : List (Nat ⊕ Nat)}
    (h : fPFinals.spec bs = some (fs, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPFinals.cost fs + writeCost (encListWith encState fs).length fs.length)
      (pcfg .start fL1 bs [] noCtr E)
      (pcfg .start qsL rest [] noCtr (Function.update E .fin (stateStore fs ++ E .fin))) := by
  have r := (fPFinals_valid gHalt (fun _ => rfl)).run fs bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPFinals.cost fs) (pcfg .start fL1 bs [] noCtr E)
    (pcfg .start (.cv .fin) rest (encListB encStateB fs).reverse noCtr E) at p
  rw [encListB_states] at p
  exact RunsTo.trans p (write_run .fin rest noCtr E fs.length _ _ (splitToks_states fs))

/-- The queried state: one record, no count, so no stripping. -/
theorem root_phase {bs rest : List Bool} {x : Nat ⊕ Nat}
    (h : fPRoot.spec bs = some (x, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPRoot.cost x + ((encState x).length + 1))
      (pcfg .start qsL bs [] noCtr E)
      (pcfg .start wL1 rest [] noCtr (Function.update E .root (stateStore [x] ++ E .root))) := by
  have r := (fPRoot_valid gHalt (fun _ => rfl)).run x bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPRoot.cost x) (pcfg .start qsL bs [] noCtr E)
    (pcfg .start .cr rest (fPRoot.enc x).reverse noCtr E) at p
  rw [fPRoot_enc] at p
  have h1 := cv_run .root .cr wL1 rfl rest noCtr (encState x) [] E
  rw [List.append_nil, splitToks_root] at h1
  have h2 := RunsTo.one (step_cv_nil .root .cr wL1 rfl rest noCtr
    (Function.update E .root (stateStore [x] ++ E .root)))
  exact RunsTo.trans p (RunsTo.trans h1 h2)

/-- The stack word, written token for token as `wordSyms`. -/
theorem word_phase {bs rest : List Bool} {w : List Nat}
    (h : fPWord.spec bs = some (w, rest)) (E : Dst → List WSym) :
    RunsTo packProgram (fPWord.cost w + ((encListWith encNat w).length + 1))
      (pcfg .start wL1 bs [] noCtr E)
      (pcfg .start dnL rest [] noCtr (Function.update E .word (wordSyms w ++ E .word))) := by
  have r := (fPWord_valid gHalt (fun _ => rfl)).run w bs rest [] noCtr h (fun _ _ => rfl)
  have p := runs_running embeds_gHalt gHalt_off E r (by simp [cfg])
  rw [List.append_nil] at p
  change RunsTo packProgram (fPWord.cost w) (pcfg .start wL1 bs [] noCtr E)
    (pcfg .start .tw rest (encListB encNum w).reverse noCtr E) at p
  rw [encListB_letters] at p
  exact RunsTo.trans p (tok_run .word .tw dnL rfl rest noCtr E (encListWith encNat w))

theorem step_done_nil (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start dnL [] [] noCtr E)
      = some (pcfg .start .ok [] [] noCtr E) := by
  show some (TM2.stepAux (extStmt Δw (finishTo .ok)) _ _) = _
  simp [finishTo, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp, pcfg,
    extCfg, cfg]

theorem step_done_cons (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start dnL (b :: bs) o cs E) = some (phlt .reject bs o cs E) := by
  show some (TM2.stepAux (extStmt Δw (finishTo .ok)) _ _) = _
  simp [finishTo, extStmt, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_inp, phlt,
    extCfg, hlt, cfg]

theorem specTail_some {bs rest : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat}
    {w : List Nat} (h : specTail bs = some ((fs, (x, w)), rest)) :
    ∃ b₁ b₂, fPFinals.spec bs = some (fs, b₁) ∧ fPRoot.spec b₁ = some (x, b₂) ∧
      fPWord.spec b₂ = some (w, rest) := by
  unfold specTail prodSpec at h
  cases h₁ : fPFinals.spec bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨fs', b₁⟩ := p
    rw [h₁] at h
    simp only at h
    cases h₂ : fPRoot.spec b₁ with
    | none => rw [h₂] at h; cases h
    | some p₂ =>
      obtain ⟨x', b₂⟩ := p₂
      rw [h₂] at h
      simp only at h
      cases h₃ : fPWord.spec b₂ with
      | none => rw [h₃] at h; cases h
      | some p₃ =>
        obtain ⟨w', r⟩ := p₃
        rw [h₃] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
        exact ⟨b₁, b₂, rfl, h₂, h₃⟩

/-- **The last tranche**: finals, queried state, stack word and the complete-input check, from
the final-state field's entry to syntax success. -/
theorem tail_run {bs : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat} {w : List Nat}
    (h : specTail bs = some ((fs, (x, w)), [])) (E : Dst → List WSym) :
    RunsTo packProgram (tailCost fs x w) (pcfg .start fL1 bs [] noCtr E)
      (pcfg .start .ok [] [] noCtr
        (Function.update (Function.update (Function.update E .fin (stateStore fs ++ E .fin))
          .root (stateStore [x] ++ E .root)) .word (wordSyms w ++ E .word))) := by
  obtain ⟨b₁, b₂, h₁, h₂, h₃⟩ := specTail_some h
  have s1 := finals_phase h₁ E
  have s2 := root_phase h₂ (Function.update E .fin (stateStore fs ++ E .fin))
  have s3 := word_phase h₃ (Function.update (Function.update E .fin (stateStore fs ++ E .fin))
    .root (stateStore [x] ++ (Function.update E .fin (stateStore fs ++ E .fin)) .root))
  rw [Function.update_of_ne (by decide : Dst.root ≠ Dst.fin)] at s2 s3
  rw [Function.update_of_ne (by decide : Dst.word ≠ Dst.root),
    Function.update_of_ne (by decide : Dst.word ≠ Dst.fin)] at s3
  have s4 := RunsTo.one (step_done_nil (Function.update (Function.update
    (Function.update E .fin (stateStore fs ++ E .fin)) .root (stateStore [x] ++ E .root))
    .word (wordSyms w ++ E .word)))
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4

/-! ### Rejection in the last tranche -/

theorem finals_cost_le (fs : List (Nat ⊕ Nat)) :
    fPFinals.cost fs + writeCost (encListWith encState fs).length fs.length
      ≤ 3 * (fPFinals.enc fs).length + 1 := by
  have h := states_cost_le fs
  change _ ≤ 3 * (encListB encStateB fs).length + 1
  rw [encListB_states]
  exact h

theorem root_cost_le (x : Nat ⊕ Nat) :
    fPRoot.cost x + ((encState x).length + 1) ≤ 3 * (fPRoot.enc x).length + 1 := by
  have h := (fPRoot_valid gHalt (fun _ => rfl)).cost_le x
  rw [fPRoot_enc, length_tokensBits] at h ⊢
  omega

theorem word_cost_le (w : List Nat) :
    fPWord.cost w + ((encListWith encNat w).length + 1) ≤ 3 * (fPWord.enc w).length + 1 := by
  have h := (fPWord_valid gHalt (fun _ => rfl)).cost_le w
  change _ ≤ 2 * (encListB encNum w).length at h
  change _ ≤ 3 * (encListB encNum w).length + 1
  rw [encListB_letters, length_tokensBits] at h ⊢
  omega

/-- **The last tranche rejects** whatever it cannot read completely — a malformed or
truncated final-state list, queried state or stack word, or bits left over after the word. -/
theorem tail_reject {bs : List Bool} (h : ∀ t, specTail bs ≠ some (t, []))
    (E : Dst → List WSym) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 3 * bs.length + 4 ∧
        RunsTo packProgram j (pcfg .start fL1 bs [] noCtr E) (phlt .reject bs' o' cs' E') := by
  have V1 := fPFinals_valid gHalt (fun _ => rfl)
  have V2 := fPRoot_valid gHalt (fun _ => rfl)
  have V3 := fPWord_valid gHalt (fun _ => rfl)
  cases h₁ : fPFinals.spec bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hr⟩ :=
      (fPFinals_valid gStay (fun _ => rfl)).rej bs [] noCtr h₁ (fun _ _ => rfl)
    exact ⟨j, bs', o', cs', E, by omega, runs_halted embeds_gStay gStay_off E hr rfl⟩
  | some p₁ =>
    obtain ⟨fs, b₁⟩ := p₁
    have e1 := V1.sound fs bs b₁ h₁
    have c1 := finals_cost_le fs
    have s1 := finals_phase h₁ E
    cases h₂ : fPRoot.spec b₁ with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hr⟩ :=
        (fPRoot_valid gStay (fun _ => rfl)).rej b₁ [] noCtr h₂ (fun _ _ => rfl)
      refine ⟨_, bs', o', cs', _, ?_,
        RunsTo.trans s1 (runs_halted embeds_gStay gStay_off _ hr rfl)⟩
      rw [e1, List.length_append]
      omega
    | some p₂ =>
      obtain ⟨x, b₂⟩ := p₂
      have e2 := V2.sound x b₁ b₂ h₂
      have c2 := root_cost_le x
      have s2 := root_phase h₂ (Function.update E .fin (stateStore fs ++ E .fin))
      cases h₃ : fPWord.spec b₂ with
      | none =>
        obtain ⟨j, bs', o', cs', hj, hr⟩ :=
          (fPWord_valid gStay (fun _ => rfl)).rej b₂ [] noCtr h₃ (fun _ _ => rfl)
        refine ⟨_, bs', o', cs', _, ?_,
          RunsTo.trans (RunsTo.trans s1 s2) (runs_halted embeds_gStay gStay_off _ hr rfl)⟩
        rw [e1, e2, List.length_append, List.length_append]
        omega
      | some p₃ =>
        obtain ⟨w, b₃⟩ := p₃
        have e3 := V3.sound w b₂ b₃ h₃
        have c3 := word_cost_le w
        have s3 := word_phase h₃ (Function.update (Function.update E .fin
          (stateStore fs ++ E .fin)) .root (stateStore [x] ++ (Function.update E .fin
            (stateStore fs ++ E .fin)) .root))
        cases b₃ with
        | nil =>
          exfalso
          apply h ((fs, (x, w)))
          unfold specTail prodSpec
          rw [h₁]
          simp only
          rw [h₂]
          simp only
          rw [h₃]
        | cons b b₃ =>
          have s4 := RunsTo.one (step_done_cons b b₃ [] noCtr (Function.update
            (Function.update (Function.update E .fin (stateStore fs ++ E .fin)) .root
              (stateStore [x] ++ (Function.update E .fin (stateStore fs ++ E .fin)) .root))
            .word (wordSyms w ++ (Function.update (Function.update E .fin
              (stateStore fs ++ E .fin)) .root (stateStore [x] ++ (Function.update E .fin
                (stateStore fs ++ E .fin)) .root)) .word)))
          refine ⟨_, b₃, [], noCtr, _, ?_,
            RunsTo.trans (RunsTo.trans (RunsTo.trans s1 s2) s3) s4⟩
          rw [e1, e2, e3]
          simp only [List.length_append, List.length_cons]
          omega

/-! ### Soundness: a complete read is a canonical encoding -/

theorem decCountB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool)
    (hD : ∀ a bs r, D bs = some (a, r) → bs = e a ++ r) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (r : List Bool),
      decCountB D n bs = some (as, r) → bs = as.flatMap e ++ r := by
  intro n
  induction n with
  | zero =>
    intro bs as r h
    simp only [decCountB, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro bs as r h
    simp only [decCountB] at h
    cases hd : D bs with
    | none => rw [hd] at h; cases h
    | some p =>
      obtain ⟨a, b₁⟩ := p
      rw [hd] at h
      cases hc : decCountB D n b₁ with
      | none => simp only [hc] at h; cases h
      | some p' =>
        obtain ⟨as', r'⟩ := p'
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hD a bs b₁ hd, ih b₁ as' r' hc, List.flatMap_cons, List.append_assoc]

theorem decListB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool)
    (hD : ∀ a bs r, D bs = some (a, r) → bs = e a ++ r) (bs : List Bool) (as : List α)
    (r : List Bool) (h : decListB D bs = some (as, r)) : bs = encListB e as ++ r := by
  unfold decListB at h
  cases hn : Stage.decNatBits bs with
  | none => rw [hn] at h; cases h
  | some p =>
    obtain ⟨n, b₁⟩ := p
    rw [hn] at h
    have hl := decCountB_length _ _ _ _ _ h
    rw [specNum_sound bs n b₁ hn, decCountB_sound D e hD n b₁ as r h, encListB, hl,
      List.append_assoc]

theorem specEdges_sound {bs : List Bool} {es : List EdgeTuple} {r : List Bool}
    (h : specEdges bs = some (es, r)) :
    bs = tokensBits (encListWith encEdge (es.map toEdge)) ++ r := by
  rw [decListB_sound _ _ (fPEdge_valid gHalt (fun _ => rfl)).sound bs es r h,
    encListB_tokens _ _ fPEdge_enc, encListWith_map]

theorem specHead4_sound {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    bs = tokensBits (encListWith encState xs) ++ (tokensBits (encListWith encNat cs) ++
      (tokensBits (encListWith encRule (rs.map toRule)) ++
        (tokensBits (encListWith encEdge (es.map toEdge)) ++ rest))) := by
  obtain ⟨b₃, h₃, h₄⟩ := specHead4_some h
  obtain ⟨b₂, hh, hr⟩ := specHead3_some h₃
  obtain ⟨b₁, hs, hl⟩ := specHead_some hh
  have e1 := (fPStates_valid gHalt (fun _ => rfl)).sound xs bs b₁ hs
  have e2 := (fPLetters_valid gHalt (fun _ => rfl)).sound cs b₁ b₂ hl
  have e3 := (fPRules_valid gHalt (fun _ => rfl)).sound rs b₂ b₃ hr
  change bs = encListB encStateB xs ++ b₁ at e1
  change b₁ = encListB encNum cs ++ b₂ at e2
  rw [encListB_states] at e1
  rw [encListB_letters] at e2
  rw [fPRules_enc] at e3
  rw [e1, e2, e3, specEdges_sound h₄]

theorem specTail_sound {bs rest : List Bool} {fs : List (Nat ⊕ Nat)} {x : Nat ⊕ Nat}
    {w : List Nat} (h : specTail bs = some ((fs, (x, w)), rest)) :
    bs = tokensBits (encListWith encState fs) ++ (tokensBits (encState x) ++
      (tokensBits (encListWith encNat w) ++ rest)) := by
  obtain ⟨b₁, b₂, h₁, h₂, h₃⟩ := specTail_some h
  have e1 := (fPFinals_valid gHalt (fun _ => rfl)).sound fs bs b₁ h₁
  have e2 := (fPRoot_valid gHalt (fun _ => rfl)).sound x b₁ b₂ h₂
  have e3 := (fPWord_valid gHalt (fun _ => rfl)).sound w b₂ rest h₃
  change bs = encListB encStateB fs ++ b₁ at e1
  change b₂ = encListB encNum w ++ rest at e3
  rw [encListB_states] at e1
  rw [encListB_letters] at e3
  rw [fPRoot_enc] at e2
  rw [e1, e2, e3]

/-- **A complete read is the encoding of the query it denotes**, so it is a string
`rawQuery` accepts. -/
theorem specAll_rawQuery {bs : List Bool} {t} (h : specAll bs = some (t, [])) :
    rawQuery bs = some (queryOf t) := by
  obtain ⟨⟨⟨⟨xs, cs⟩, rs⟩, es⟩, fs, x, w⟩ := t
  unfold specAll prodSpec at h
  cases h₁ : specHead4 bs with
  | none => rw [h₁] at h; cases h
  | some p =>
    obtain ⟨hd, b₄⟩ := p
    rw [h₁] at h
    cases h₂ : specTail b₄ with
    | none => simp only [h₂] at h; cases h
    | some p' =>
      obtain ⟨tl, r⟩ := p'
      simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have e1 := specHead4_sound h₁
      have e2 := specTail_sound h₂
      have he : bs = tokensBits (encQuery (queryOf ((((xs, cs), rs), es), (fs, (x, w))))) := by
        rw [e1, e2]
        simp [encQuery, queryOf, tokensBits_append, List.append_assoc]
      rw [he]
      exact rawQuery_encQuery _

/-! ### The whole syntax -/

theorem specTail_tokens (fs : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) (w : List Nat) (ts : List Tok) :
    specTail (tokensBits (encListWith encState fs ++ (encState x ++ (encListWith encNat w ++ ts))))
      = some ((fs, (x, w)), tokensBits ts) := by
  have h1 : fPFinals.spec (tokensBits (encListWith encState fs ++
      (encState x ++ (encListWith encNat w ++ ts))))
      = some (fs, tokensBits (encState x ++ (encListWith encNat w ++ ts))) := by
    change decListB specState _ = _
    rw [agree_list agree_state, decListWith_encListWith _ _ decState_encState]
    rfl
  have h2 : fPRoot.spec (tokensBits (encState x ++ (encListWith encNat w ++ ts)))
      = some (x, tokensBits (encListWith encNat w ++ ts)) := by
    change specState _ = _
    rw [agree_state, decState_encState]
    rfl
  have h3 : fPWord.spec (tokensBits (encListWith encNat w ++ ts)) = some (w, tokensBits ts) := by
    change decListB specNum _ = _
    rw [agree_list agree_num, decListWith_encListWith _ _ decNat_encNat]
    rfl
  unfold specTail prodSpec
  rw [h1]
  simp only
  rw [h2]
  simp only
  rw [h3]

theorem recsAll_eq (q : Query) :
    Function.update (Function.update (Function.update
        (recs4 q.states q.letters q.rules q.edges) .fin
          (stateStore q.final ++ recs4 q.states q.letters q.rules q.edges .fin))
        .root (stateStore [q.queryState] ++ recs4 q.states q.letters q.rules q.edges .root))
        .word (wordSyms q.stack ++ recs4 q.states q.letters q.rules q.edges .word)
      = recsAll q := by
  funext d
  cases d <;> simp [recs4, recsAll, Function.update]

/-- **From raw bits to syntax success**: whenever `rawQuery bs = some q`, exactly `fullCost q`
transitions from the packer's initial configuration to `ok`, every region of the prepared frame
on its record stack, the input exhausted, echo, counters, scratch and accumulator empty. No
validity premise: semantic validity is not checked here. -/
theorem pack_full_run {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start .ok [] [] noCtr (recsAll q)) := by
  rw [rawQuery_bits h]
  have s1 := pack4_encQuery q
  have ht := specTail_tokens q.final q.queryState q.stack []
  rw [List.append_nil, tokensBits] at ht
  have hf : tokensBits (finalTailToks q)
      = tokensBits (encListWith encState q.final ++ (encState q.queryState ++
          encListWith encNat q.stack)) := by
    simp [finalTailToks, List.append_assoc]
  rw [hf] at s1
  have s2 := tail_run ht (recs4 q.states q.letters q.rules q.edges)
  rw [recsAll_eq] at s2
  exact RunsTo.trans s1 s2

theorem pack4Cost_le {bs rest : List Bool} {xs : List (Nat ⊕ Nat)} {cs : List Nat}
    {rs : List RuleTuple} {es : List EdgeTuple}
    (h : specHead4 bs = some ((((xs, cs), rs), es), rest)) :
    packCost xs cs + ruleCost rs + edgesCost es + 4 * rest.length ≤ 4 * bs.length + 3 := by
  have e := specHead4_sound h
  have c1 := packCost_le xs cs
  have c2 := ruleCost_le rs
  have c3 := edgesCost_le es
  rw [tokensBits_append, List.length_append] at c1
  rw [e]
  simp only [List.length_append]
  omega

/-- **Bounded rejection on arbitrary bits**: whenever `rawQuery bs = none` — odd or truncated
bits, a malformed field, or bits left over after a complete query — the packer halts in
`reject` within `4 * |bits| + 7` transitions. -/
theorem pack_full_reject {bs : List Bool} (h : rawQuery bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit) (E' : Dst → List WSym),
      j ≤ 4 * bs.length + 7 ∧
        RunsTo packProgram j (pcfg .start packEntry bs [] noCtr noRec)
          (phlt .reject bs' o' cs' E') := by
  cases h₁ : specHead4 bs with
  | none => exact pack4_reject h₁
  | some p =>
    obtain ⟨⟨⟨⟨xs, cs⟩, rs⟩, es⟩, b₄⟩ := p
    have ht : ∀ t, specTail b₄ ≠ some (t, []) := by
      intro t ht
      have hs : specAll bs = some (((((xs, cs), rs), es), t), []) := by
        unfold specAll prodSpec
        rw [h₁]
        simp only
        rw [ht]
      rw [specAll_rawQuery hs] at h
      cases h
    obtain ⟨j, bs', o', cs', E', hj, hr⟩ := tail_reject ht (recs4 xs cs (rs.map toRule)
      (es.map toEdge))
    have hc := pack4Cost_le h₁
    exact ⟨_, bs', o', cs', E', by omega, RunsTo.trans (pack4_run h₁) hr⟩

/-- **Against #7936's frame, under its validity premise**: when `rawFrame` packs a frame, the
machine reaches syntax success with exactly that frame's regions on its record stacks. -/
theorem pack_full_rawFrame {bs : List Bool} {trailer frame : List WSym}
    (h : rawFrame bs trailer = some frame) :
    ∃ q : Query, rawQuery bs = some q ∧ valid q = true ∧
      RunsTo packProgram (fullCost q) (pcfg .start packEntry bs [] noCtr noRec)
        (pcfg .start .ok [] [] noCtr (recsAll q)) ∧
      frame = frameOf (recsAll q) trailer := by
  obtain ⟨q, hq, hv, rfl⟩ := rawFrame_eq_some_iff.mp h
  exact ⟨q, hq, hv, pack_full_run hq, rfl⟩

/-! ## Assembly: every region onto one frame stack -/

theorem regionD_ne {d : Dst} (h : regionD d = true) : d ≠ .tmp ∧ d ≠ .frame := by
  cases d <;> simp_all [regionD]

theorem asmState_region {R : Dst → List WSym} {F : List WSym} {m : Dst → Bool} {d : Dst}
    (hr : regionD d = true) (hm : m d = false) : asmState R F m d = R d := by
  have := regionD_ne hr
  simp [asmState, this.2, hr, hm]

theorem asmState_tmp (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) :
    asmState R F m .tmp = [] := by simp [asmState, regionD]

theorem asmState_push (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (x : WSym) :
    Function.update (asmState R F m) .frame (x :: asmState R F m .frame)
      = asmState R (x :: F) m := by
  funext k
  by_cases hk : k = .frame
  · subst hk; simp [asmState]
  · simp [asmState, hk, Function.update]

theorem asmState_move (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (d : Dst)
    (hr : regionD d = true) (hm : m d = false) (X : List WSym) :
    Function.update (Function.update (Function.update (Function.update (asmState R F m) d [])
        .tmp X) .tmp []) .frame (R d ++ asmState R F m .frame)
      = asmState R (R d ++ F) (Function.update m d true) := by
  funext k
  cases d <;> simp [regionD] at hr <;> cases k <;> simp [asmState, Function.update, regionD]

theorem step_a2_end (d : Dst) (E : Dst → List WSym) (hE : E .tmp = []) :
    TM2.step packProgram (pcfg .start (.a2 d) [] [] noCtr E)
      = some (TM2.stepAux (asmNext d) .reject (extStk (stks [] [] noCtr) E)) :=
  step_xfer_end .tmp .frame (.a2 d) (asmNext d) rfl [] [] noCtr E hE

/-- **One region onto the frame**: moved to scratch reversed, then back onto the frame, so its
order survives; scratch empty again. -/
theorem move_run (R : Dst → List WSym) (F : List WSym) (m : Dst → Bool) (d : Dst)
    (hr : regionD d = true) (hm : m d = false) (hp : ∀ x ∈ R d, Plain x) :
    RunsTo packProgram (2 * (R d).length + 1) (pcfg .start (.a1 d) [] [] noCtr (asmState R F m))
      (pcfg .start (.a2 d) [] [] noCtr (asmState R (R d ++ F) (Function.update m d true))) := by
  have hne := regionD_ne hr
  have s1 := xfer_run d .tmp (.a1 d) _ rfl hne.1 [] [] noCtr (R d) (asmState R F m) hp
    (asmState_region hr hm)
  rw [asmState_tmp, List.append_nil] at s1
  have hd : (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse) d
      = [] := by
    rw [Function.update_of_ne hne.1, Function.update_self]
  have s2 := RunsTo.one (step_xfer_end d .tmp (.a1 d) _ rfl [] [] noCtr _ hd)
  have hs2 : TM2.stepAux (.load (fun _ => .start) (.goto fun _ => .a2 d)) St.reject
      (extStk (stks [] [] noCtr)
        (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse))
      = pcfg .start (.a2 d) [] [] noCtr
        (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse) := rfl
  rw [hs2] at s2
  have s3 := xfer_run .tmp .frame (.a2 d) (asmNext d) rfl (by decide) [] [] noCtr
    (R d).reverse (Function.update (Function.update (asmState R F m) d []) .tmp (R d).reverse)
    (fun x hx => hp x (List.mem_reverse.mp hx)) (Function.update_self _ _ _)
  rw [List.reverse_reverse, Function.update_of_ne (by decide : Dst.frame ≠ Dst.tmp),
    Function.update_of_ne hne.2.symm, asmState_move R F m d hr hm] at s3
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans s1 s2) s3) (by simp; omega)

theorem plainOf {R : Dst → List WSym} (hp : ∀ d, regionD d = true → ∀ x ∈ R d, Plain x)
    (d : Dst) (hd : regionD d = true := by rfl) : ∀ x ∈ R d, Plain x := hp d hd

/-- **The assembly**: from syntax success to the handoff, every region moved onto the frame
stack in `frameOf`'s order with its marks, every other stack left empty. -/
theorem asm_run (R : Dst → List WSym) (hp : ∀ d, regionD d = true → ∀ x ∈ R d, Plain x)
    (F : List WSym) :
    RunsTo packProgram (asmCost R) (pcfg .start .ok [] [] noCtr (asmState R F (fun _ => false)))
      (pcfg .start .hand [] [] noCtr (asmState R (frameOf R F) (fun _ => true))) := by
  -- the first mark
  have s0 : RunsTo packProgram 1 (pcfg .start .ok [] [] noCtr (asmState R F (fun _ => false)))
      (pcfg .start (.a1 .fin) [] [] noCtr (asmState R (.ssep :: F) (fun _ => false))) := by
    apply RunsTo.one
    show some (TM2.stepAux (pushRec .frame .ssep (goA1 .fin)) _ _) = _
    simp only [pushRec, goA1, TM2.stepAux, extStk_update_inr, extStk_inr]
    rw [asmState_push]
    rfl
  -- one region and the marks after it
  have step : ∀ (d d' : Dst) (G : List WSym) (m : Dst → Bool) (ms : List WSym),
      regionD d = true → m d = false →
      TM2.stepAux (asmNext d) .reject (extStk (stks [] [] noCtr)
          (asmState R (R d ++ G) (Function.update m d true)))
        = pcfg .start (.a1 d') [] [] noCtr
          (asmState R (ms ++ (R d ++ G)) (Function.update m d true)) →
      RunsTo packProgram (2 * (R d).length + 2) (pcfg .start (.a1 d) [] [] noCtr (asmState R G m))
        (pcfg .start (.a1 d') [] [] noCtr
          (asmState R (ms ++ (R d ++ G)) (Function.update m d true))) := by
    intro d d' G m ms hr hm hN
    have s := move_run R G m d hr hm (hp d hr)
    have e := RunsTo.one (step_a2_end d (asmState R (R d ++ G) (Function.update m d true))
      (asmState_tmp _ _ _))
    rw [hN] at e
    exact RunsTo.cast (RunsTo.trans s e) (by omega)
  have one (x : WSym) (G : List WSym) (m : Dst → Bool) (k : TM2.Stmt palph PLbl St) :
      TM2.stepAux (pushRec .frame x k) .reject (extStk (stks [] [] noCtr) (asmState R G m))
        = TM2.stepAux k .reject (extStk (stks [] [] noCtr) (asmState R (x :: G) m)) := by
    simp only [pushRec, TM2.stepAux, extStk_update_inr, extStk_inr]
    rw [asmState_push]
  have go (d : Dst) (G : List WSym) (m : Dst → Bool) :
      TM2.stepAux (goA1 d) .reject (extStk (stks [] [] noCtr) (asmState R G m))
        = pcfg .start (.a1 d) [] [] noCtr (asmState R G m) := rfl
  let m0 : Dst → Bool := fun _ => false
  let m1 := Function.update m0 .fin true
  let m2 := Function.update m1 .root true
  let m3 := Function.update m2 .word true
  let m4 := Function.update m3 .letr true
  let m5 := Function.update m4 .rule true
  let m6 := Function.update m5 .edge true
  let m7 := Function.update m6 .decl true
  have r1 := step .fin .root (.ssep :: F) m0 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r2 := step .root .word ([.ssep] ++ (R .fin ++ (.ssep :: F))) m1 [.ssep, .zmark] rfl rfl
    (by simp only [asmNext]; rw [one, one, go]; rfl)
  have r3 := step .word .letr ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++
    (.ssep :: F))))) m2 [.ssep, .vmark] rfl rfl
    (by simp only [asmNext]; rw [one, one, go]; rfl)
  have r4 := step .letr .rule ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++
    ([.ssep] ++ (R .fin ++ (.ssep :: F))))))) m3 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r5 := step .rule .edge ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++ (R .word ++
    ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F))))))))) m4 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have r6 := step .edge .decl ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++
    (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F)))))))))))
    m5 [.ssep] rfl rfl
    (by simp only [asmNext]; rw [one, go]; rfl)
  have s7 := move_run R ([.ssep] ++ (R .edge ++ ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++
    ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++
      (.ssep :: F))))))))))))) m6 .decl rfl rfl (hp .decl rfl)
  have e7 := RunsTo.one (step_a2_end .decl (asmState R (R .decl ++ ([.ssep] ++ (R .edge ++
    ([.ssep] ++ (R .rule ++ ([.ssep] ++ (R .letr ++ ([.ssep, .vmark] ++ (R .word ++
      ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++ (R .fin ++ (.ssep :: F)))))))))))))) m7)
    (asmState_tmp _ _ _))
  have h7 : TM2.stepAux (asmNext .decl) .reject (extStk (stks [] [] noCtr)
      (asmState R (R .decl ++ ([.ssep] ++ (R .edge ++ ([.ssep] ++ (R .rule ++ ([.ssep] ++
        (R .letr ++ ([.ssep, .vmark] ++ (R .word ++ ([.ssep, .zmark] ++ (R .root ++ ([.ssep] ++
          (R .fin ++ (.ssep :: F)))))))))))))) m7))
      = pcfg .start .hand [] [] noCtr (asmState R (frameOf R F) m7) := rfl
  rw [h7] at e7
  have hm7 : asmState R (frameOf R F) m7 = asmState R (frameOf R F) (fun _ => true) := by
    funext k
    cases k <;> simp [asmState, regionD, m7, m6, m5, m4, m3, m2, m1, m0, Function.update]
  rw [hm7] at e7
  exact RunsTo.cast (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.trans s0 r1) r2) r3) r4) r5) r6) s7) e7)
    (by simp [asmCost]; omega)

theorem asmState_done (R : Dst → List WSym) (F : List WSym) :
    asmState R F (fun _ => true) = handE F := by
  funext k
  cases k <;> simp [asmState, handE, noRec, Function.update, regionD]

theorem recsAll_asmState (q : Query) (trailer : List WSym) :
    asmState (recsAll q) trailer (fun _ => false) = Function.update (recsAll q) .frame trailer := by
  funext k
  cases k <;> simp [asmState, recsAll, Function.update, regionD]

theorem recsAll_plain (q : Query) : ∀ d, regionD d = true → ∀ x ∈ recsAll q d, Plain x := by
  intro d hd
  cases d <;> simp [regionD] at hd
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact tokens_plain _
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact storeSyms_plain _
  · exact tokens_plain _

/-- **The assembly of a query's regions**, from syntax success with any trailer on the frame
stack: the handoff, the frame stack holding exactly `Store.queryFrame`, every other stack
empty. -/
theorem assemble_run (q : Query) (trailer : List WSym) :
    RunsTo packProgram (asmCost (recsAll q))
      (pcfg .start .ok [] [] noCtr (Function.update (recsAll q) .frame trailer))
      (pcfg .start .hand [] [] noCtr (handE (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack trailer))) := by
  have r := asm_run (recsAll q) (recsAll_plain q) trailer
  rw [recsAll_asmState, asmState_done] at r
  exact r

/-- **From raw bits to the assembled frame.** Whenever `rawQuery bs = some q`: exactly
`fullCost q + asmCost (recsAll q)` transitions from the initial configuration on `bs` to the
handoff, with `Store.queryFrame` of the query on the frame stack and every other stack —
input, echo, counters, scratch, accumulator and every record stack — empty. -/
theorem pack_assemble {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q + asmCost (recsAll q))
      (pcfg .start packEntry bs [] noCtr noRec)
      (pcfg .start .hand [] [] noCtr (handE (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack []))) := by
  have r1 := pack_full_run h
  have r2 := assemble_run q []
  have he : Function.update (recsAll q) .frame [] = recsAll q := by
    funext k; cases k <;> simp [recsAll, Function.update]
  rw [he] at r2
  exact RunsTo.trans r1 r2

/-- The handoff halts in `accept`, changing nothing. -/
theorem step_hand (s : St) (bs o : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg s .hand bs o cs E) = some (phlt .accept bs o cs E) := rfl

theorem pack_assemble_accept {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    RunsTo packProgram (fullCost q + asmCost (recsAll q) + 1)
      (pcfg .start packEntry bs [] noCtr noRec)
      (phlt .accept [] [] noCtr (handE (queryFrame q.states q.system q.automaton q.letters
        q.queryState q.stack []))) :=
  RunsTo.trans (pack_assemble h) (RunsTo.one (step_hand _ _ _ _ _))

/-! ### Uniform linear bounds -/

theorem length_encListWith' {α : Type} (f : α → List Tok) (l : List α) :
    (encListWith f l).length = l.length + 1 + (l.flatMap f).length := by
  simp [encListWith, length_encNat]

theorem letterStore_length (cs : List Nat) :
    (letterStore cs).length = (cs.flatMap encNat).length + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [letterStore, storeSyms, recSyms] at ih ⊢
    omega

theorem edgeStore_length (es : List (Saturation.Edge (Nat ⊕ Nat) Nat)) :
    (edgeStore es).length = (es.flatMap encEdge).length + es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [length_edgeStore_cons, ih, List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem length_encQuery (q : Query) :
    (encQuery q).length = (encListWith encState q.states).length
      + (encListWith encNat q.letters).length + (encListWith encRule q.rules).length
      + (encListWith encEdge q.edges).length + (encListWith encState q.final).length
      + (encState q.queryState).length + (encListWith encNat q.stack).length := by
  simp [encQuery]
  omega

/-- The seven regions hold three fewer symbols than the encoding has tokens. -/
theorem regionSum_le (q : Query) :
    (recsAll q .decl).length + (recsAll q .letr).length + (recsAll q .rule).length
      + (recsAll q .edge).length + (recsAll q .fin).length + (recsAll q .root).length
      + (recsAll q .word).length + 3 ≤ (encQuery q).length := by
  have h1 := stateStore_length q.states
  have h2 := letterStore_length q.letters
  have h3 := edgeStore_length q.edges
  have h4 := stateStore_length q.final
  have h5 := stateStore_length [q.queryState]
  have l1 := length_encListWith' encState q.states
  have l2 := length_encListWith' encNat q.letters
  have l4 := length_encListWith' encEdge q.edges
  have l5 := length_encListWith' encState q.final
  rw [length_encQuery]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.length_nil] at h5
  simp only [recsAll, ruleRegion, wordSyms, List.length_map]
  omega

theorem frameOf_recsAll' (q : Query) (trailer : List WSym) :
    frameOf (recsAll q) trailer = queryFrame q.states q.system q.automaton q.letters
      q.queryState q.stack trailer := rfl

theorem frameOf_length (R : Dst → List WSym) (trailer : List WSym) :
    (frameOf R trailer).length = (R .decl).length + (R .letr).length + (R .rule).length
      + (R .edge).length + (R .fin).length + (R .root).length + (R .word).length + 9
      + trailer.length := by
  simp [frameOf]
  omega

/-- **The frame is linear in the input**: twice its length is at most the input's bit length,
twice the trailer's, and twelve. -/
theorem frame_length_le (q : Query) (trailer : List WSym) :
    2 * (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack trailer).length
      ≤ (tokensBits (encQuery q)).length + 2 * trailer.length + 12 := by
  rw [← frameOf_recsAll', frameOf_length, length_tokensBits]
  have := regionSum_le q
  omega

theorem tailCost_le (fs : List (Nat ⊕ Nat)) (x : Nat ⊕ Nat) (w : List Nat) :
    tailCost fs x w ≤ 3 * (tokensBits (encListWith encState fs ++ (encState x
      ++ encListWith encNat w))).length + 4 := by
  have c1 := finals_cost_le fs
  have c2 := root_cost_le x
  have c3 := word_cost_le w
  change _ ≤ 3 * (encListB encStateB fs).length + 1 at c1
  change _ ≤ 3 * (encListB encNum w).length + 1 at c3
  rw [encListB_states] at c1
  rw [encListB_letters] at c3
  rw [fPRoot_enc] at c2
  rw [tokensBits_append, tokensBits_append]
  simp only [List.length_append]
  unfold tailCost
  omega

theorem fullCost_le (q : Query) : fullCost q ≤ 4 * (tokensBits (encQuery q)).length + 7 := by
  have hh := specHead4_tokens q.states q.letters q.rules q.edges (finalTailToks q)
  have c1 := pack4Cost_le hh
  have c2 := tailCost_le q.final q.queryState q.stack
  have hf : tokensBits (finalTailToks q) = tokensBits (encListWith encState q.final ++
      (encState q.queryState ++ encListWith encNat q.stack)) := by
    simp [finalTailToks, List.append_assoc]
  rw [hf] at c1
  rw [encQuery_split4]
  unfold fullCost
  omega

/-- **Linear in the input**: from raw bits to the assembled frame, at most five transitions per
bit, plus a constant. -/
theorem assembleCost_le (q : Query) :
    fullCost q + asmCost (recsAll q) ≤ 5 * (tokensBits (encQuery q)).length + 24 := by
  have c := fullCost_le q
  have f := regionSum_le q
  rw [length_tokensBits] at c ⊢
  unfold asmCost
  omega

theorem pack_assemble_le {bs : List Bool} {q : Query} (h : rawQuery bs = some q) :
    fullCost q + asmCost (recsAll q) ≤ 5 * bs.length + 24 ∧
      2 * (queryFrame q.states q.system q.automaton q.letters q.queryState q.stack []).length
        ≤ bs.length + 12 := by
  rw [rawQuery_bits h]
  exact ⟨assembleCost_le q, by simpa using frame_length_le q []⟩

end Silmaril.Proofs.Computability.Pds.Pack

end
