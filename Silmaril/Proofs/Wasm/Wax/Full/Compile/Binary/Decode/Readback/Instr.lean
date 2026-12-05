module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Types

public section

/-! # Readback of instructions (decoding without a hint table) -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

theorem readsN_of_reads {α : Type} {d : Dec α} {bs : List UInt8} {a : α} (h : Reads d bs a) :
    ReadsN d bs a := fun c rest _ hp hc => h c rest hp hc

theorem readsN_pure {α : Type} (a : α) : ReadsN (pure a : Dec α) [] a :=
  readsN_of_reads (reads_pure a)

theorem readsN_bind {α β : Type} {d : Dec α} {f : α → Dec β} {b₁ b₂ : List UInt8} {a : α} {r : β}
    (h₁ : ReadsN d b₁ a) (h₂ : ReadsN (f a) b₂ r) : ReadsN (d >>= f) (b₁ ++ b₂) r := by
  intro c rest hh hp hc
  have e₁ := h₁ c (b₂ ++ rest) hh hp (by rw [hc, List.append_assoc])
  have hc₂ : ({ c with pos := c.pos + b₁.length } : Cursor).rest = b₂ ++ rest := by
    simp only [Cursor.rest] at hc ⊢
    rw [← List.drop_drop, hc, List.append_assoc, List.drop_left]
  have hp₂ : c.pos + b₁.length ≤ c.bytes.size := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp at hp ⊢; omega
  have e₂ := h₂ { c with pos := c.pos + b₁.length } rest hh hp₂ hc₂
  simp only [StateT.run, bind, StateT.bind, Except.bind] at e₁ e₂ ⊢
  rw [e₁]; simp only; rw [e₂]
  simp [Nat.add_assoc]

theorem readsN_bind_nil {α β : Type} {d : Dec α} {f : α → Dec β} {bs : List UInt8} {a : α} {r : β}
    (h₁ : ReadsN d bs a) (h₂ : ReadsN (f a) [] r) : ReadsN (d >>= f) bs r := by
  simpa using readsN_bind h₁ h₂

theorem readsN_congr {α : Type} {d : Dec α} {bs bs' : List UInt8} {a : α}
    (h : ReadsN d bs a) (e : bs = bs') : ReadsN d bs' a := e ▸ h

theorem readsN_pos_bind {α : Type} {f : Nat → Dec α} {bs : List UInt8} {a : α}
    (h : ∀ p, ReadsN (f p) bs a) : ReadsN (pos >>= f) bs a := by
  intro c rest hh hp hc
  have := h c.pos c rest hh hp hc
  simpa [StateT.run, bind, StateT.bind, pos, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

theorem readsN_get_bind {α : Type} {f : Cursor → Dec α} {bs : List UInt8} {a : α}
    (h : ∀ c, ReadsN (f c) bs a) : ReadsN (get >>= f) bs a := by
  intro c rest hh hp hc
  have := h c c rest hh hp hc
  simpa [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

theorem readsN_takeHints_bind {α : Type} (off : Nat) {f : List (Hints Nat) → Dec α}
    {bs : List UInt8} {a : α} (h : ReadsN (f []) bs a) : ReadsN (takeHints off >>= f) bs a := by
  intro c rest hh hp hc
  have := h c rest hh hp hc
  simpa [takeHints, hh, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind, pure, StateT.pure, Except.pure] using this

/-- An instruction read through `plainInstr`. -/
theorem readsN_instr_plain (fuel : Nat) (op : UInt8) {bs : List UInt8} {i : BInstr}
    (hop : op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F)
    (h : ∀ s, ReadsN (plainInstr s op.toNat) bs i) : ReadsN (instr (fuel + 1)) (op :: bs) i := by
  unfold instr
  refine readsN_pos_bind fun s => readsN_get_bind fun c => readsN_takeHints_bind _ ?_
  refine readsN_bind (readsN_of_reads (reads_readByte _ op)) ?_
  obtain ⟨h2, h3, h4, h6, h1f⟩ := hop
  split
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact readsN_bind_nil (h s) (by simpa using readsN_pure i)

/-- What the instruction readback law says of one instruction: the writer emits a
non-empty byte string that starts with a non-terminator, and `instr` reads it back with
any fuel above three times its length. -/
def InstrRB (i : BInstr) : Prop :=
  ∃ b bs, Emits (Binary.instr i) (b :: bs) ∧ isTerminator b.toNat = false ∧
    ∀ fuel, 3 * (b :: bs).length < fuel → ReadsN (instr fuel) (b :: bs) i

theorem rb_leaf {i : BInstr} (op : UInt8) {imm : List UInt8} (he : Emits (Binary.instr i) (op :: imm))
    (hop : op.toNat ≠ 0x02 ∧ op.toNat ≠ 0x03 ∧ op.toNat ≠ 0x04 ∧ op.toNat ≠ 0x06 ∧
      op.toNat ≠ 0x1F ∧ isTerminator op.toNat = false)
    (hr : ∀ s, ReadsN (plainInstr s op.toNat) imm i) : InstrRB i := by
  obtain ⟨h2, h3, h4, h6, h1f, ht⟩ := hop
  refine ⟨op, imm, he, ht, fun fuel hf => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  exact readsN_instr_plain k op ⟨h2, h3, h4, h6, h1f⟩ hr

theorem uleb_lit {n : Nat} (h : n < 128) : uleb n = [n.toUInt8] := uleb_small h

example : InstrRB .nop :=
  rb_leaf 0x01 (by simpa [Binary.instr] using emits_byte 0x01) (by decide) fun s => by
    simp only [plainInstr]; exact readsN_pure _

example (f : Nat) (hf : f < 2 ^ 32) : InstrRB (.call f) :=
  rb_leaf 0x10 (by simpa [Binary.instr] using emits_seq (emits_byte 0x10) (emits_u32 "function index" hf))
    (by decide) fun s => by
      simp only [plainInstr]
      exact readsN_bind_nil (readsN_of_reads (reads_u32 _ hf)) (readsN_pure _)

example (t : Nat) (ht : t < 2 ^ 32) : InstrRB (.structNew t) :=
  rb_leaf 0xFB (imm := uleb 0 ++ uleb t)
    (by simpa [Binary.instr, uleb_lit] using emits_seq (emits_bytes [0xFB, 0x00]) (emits_u32 "type index" ht))
    (by decide) fun s => by
      simp only [plainInstr]
      refine readsN_bind (readsN_of_reads (reads_u32 _ (by decide))) ?_
      simp only [gcInstr]
      exact readsN_bind_nil (readsN_of_reads (reads_u32 _ ht)) (readsN_pure _)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
