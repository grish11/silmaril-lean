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

theorem gStay_off : ∀ l, ¬ IsQ l → gStay l = .goto fun _ => l := by
  intro l hl
  cases l with
  | q q => exact absurd ⟨q, rfl⟩ hl
  | cv d => rfl
  | sp d => rfl
  | tk => rfl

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

theorem step_cv (d : Dst) (t : Tok) (bs o : List Bool) (cs : Ctr → List Unit)
    (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start (.cv d) bs ((tokenBits t).reverse ++ o) cs E)
      = some (pcfg .start (.cv d) bs o cs (Function.update E d (splitToks [t] ++ E d))) := by
  cases t <;>
  · show some (TM2.stepAux (cvStmt d) _ _) = _
    simp [cvStmt, popEcho, pushRec, cvNext, TM2.stepAux, tokenBits, extStk_update_inl,
      extStk_update_inr, extStk_inl, extStk_inr, stks, upd_out, pcfg, extCfg, cfg, splitToks]

theorem step_cv_nil (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) (E : Dst → List WSym) :
    TM2.step packProgram (pcfg .start (.cv d) bs [] cs E)
      = some (pcfg .start (.sp d) bs [] cs E) := by
  show some (TM2.stepAux (cvStmt d) _ _) = _
  simp [cvStmt, popEcho, TM2.stepAux, extStk_update_inl, extStk_inl, stks, upd_out, pcfg,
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
theorem cv_run (d : Dst) (bs : List Bool) (cs : Ctr → List Unit) :
    ∀ (ts : List Tok) (o : List Bool) (E : Dst → List WSym),
      RunsTo packProgram ts.length (pcfg .start (.cv d) bs ((tokensBits ts).reverse ++ o) cs E)
        (pcfg .start (.cv d) bs o cs (Function.update E d (splitToks ts ++ E d))) := by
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
    have h2 := RunsTo.one (step_cv d t bs o cs (Function.update E d (splitToks ts ++ E d)))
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
  have h1 := cv_run d bs cs (encNat n ++ body) [] E
  rw [List.append_nil] at h1
  have h2 := RunsTo.one (step_cv_nil d bs cs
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

end Silmaril.Proofs.Computability.Pds.Pack

end
