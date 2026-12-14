module

public import Silmaril.Logic.PwTInstitution.Sparc.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-! A closed §3.3 pomset that reads the initializer before its flush. -/

public section

namespace Silmaril.Proofs.Logic.PwTInstitution.Sparc

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Logic.PwTInstitution.Sparc
open Pomset

private theorem enqueue {e : VExp PwT.Loc Int} {L : Buf PwT.Loc Int}
    {a : Act PwT.Loc Int} {v : Int} (x : PwT.Loc) (h : (single a, v, L) ∈ e.pb L) :
    ∃ P, (P, L ++ [(x, v)]) ∈ (Cmd.assign x e).pt L ∧
      P.IsLinearization [a, .bufWrite x v] := by
  obtain ⟨Q, hQ, ⟨j⟩⟩ := exists_flushAround_of_pb e.pb h
  let B := single.{0} (Act.bufWrite x v)
  have hb : (seq Q B, L ++ [(x, v)]) ∈ (Cmd.assign x e).pb L := ⟨Q, v, L, hQ, rfl⟩
  obtain ⟨P, hP, ⟨k⟩⟩ := exists_flushAroundCmd_of_pb (Cmd.assign x e).pb hb
  exact ⟨P, hP, (((isLinearization_single a).of_iso j.symm).seq_append
    (isLinearization_single _)).of_iso k.symm⟩

theorem initialized_buffered (c : PwT.Copy) (i : UInt8) :
    ∃ P ∈ (program (initialized c i)).ptso,
      P.IsLinearization [.skip, .bufWrite c.src (integer i), .read c.src (integer i),
        .bufWrite c.dst (integer i), .write c.src (integer i), .write c.dst (integer i)] := by
  let v := integer i
  let L := [(c.src, v)]
  let K := L ++ [(c.dst, v)]
  obtain ⟨A, ha, la⟩ := enqueue (e := .val v) (L := []) (a := .skip) (v := v) c.src rfl
  have read : (single (.read c.src v), v, L) ∈ (VExp.var c.src).pb L :=
    ⟨v, .inl (by simp [L, Buf.lookup]), rfl⟩
  obtain ⟨B, hb, lb⟩ := enqueue c.dst read
  have body : (seq A B, K) ∈ (program (initialized c i)).pb [] :=
    ⟨A, L, B, K, ha, hb, rfl⟩
  refine ⟨seq (seq (Buf.pomset []) (seq A B)) (Buf.pomset K),
    mem_flushAroundCmd.mpr ⟨[], [], _, K, K, rfl, body, rfl, rfl⟩, ?_⟩
  exact ((isLinearization_ofList []).seq_append (la.seq_append lb)).seq_append
    (isLinearization_ofList _)

end Silmaril.Proofs.Logic.PwTInstitution.Sparc
