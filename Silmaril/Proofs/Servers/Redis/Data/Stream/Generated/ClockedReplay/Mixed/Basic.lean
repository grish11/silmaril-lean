module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed.Defs
import Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

-- Use the same aliases the Defs module provides
abbrev Limits := Silmaril.Servers.Redis.Data.Limits
abbrev Response := Silmaril.Servers.Redis.Data.Response
abbrev Store := Silmaril.Servers.Redis.Data.Store
abbrev Bytes := Silmaril.Servers.Redis.Bytes

-- Bring in the Mixed profile's definitions
open Silmaril.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed
  (FrameKind XaddFrame LegacyFrame MixedTraceSpec legacyStep decodeStep wireReplay
   concretize extractExact mixedAtomic)

/-! ## legacyStep soundness -/

theorem legacyStep_sound {limits : Limits} {store next : Store}
    {request : Silmaril.Servers.Redis.WireHistory.Request} {reply : Response}
    (h : legacyStep limits store request = some (reply, next)) :
    Silmaril.Servers.Redis.Data.AdmissibleHistory.atomic limits store request reply next := by
  rw [← Silmaril.Servers.Redis.WireHistory.observedStep_eq]
  unfold legacyStep at h
  match hw : Silmaril.Servers.Redis.WireHistory.stepWith limits store request [] with
  | none => simp [hw] at h
  | some (spec, store') =>
    simp [hw, bind, Option.bind] at h
    unfold concretize at h
    match spec with
    | .error err =>
      simp [Option.map] at h
      obtain ⟨hrep, hst⟩ := h
      subst hst
      exact ⟨[], Except.error err, hw, by subst hrep; rfl⟩
    | .ok replySpec =>
      simp at h
      match hx : extractExact replySpec with
      | none => simp [hx] at h
      | some reply' =>
        simp [hx, Option.map] at h
        obtain ⟨hrep, hst⟩ := h
        subst hst
        cases replySpec with
        | exact expected =>
          simp [extractExact] at hx; subst hx
          exact ⟨[], Except.ok (Silmaril.Servers.Redis.Data.Hash.ReplySpec.exact expected),
            hw, by subst hrep; rfl⟩
        | permutation => simp [extractExact] at hx
        | randomField => simp [extractExact] at hx
        | sample => simp [extractExact] at hx

/-! ## wireReplay → MixedTraceSpec -/

theorem wireReplay_forward {limits : Limits} {store₀ : Store} {bytes : Bytes}
    {schedule : List FrameKind} {replies : List Response} {store₁ : Store}
    {suffix : Bytes}
    (h : wireReplay limits store₀ bytes schedule = some (replies, store₁, suffix)) :
    MixedTraceSpec limits store₀ bytes schedule replies store₁ suffix := by
  induction schedule generalizing store₀ bytes replies with
  | nil =>
    simp [wireReplay] at h
    obtain ⟨hreplies, hstore, hbytes⟩ := h
    subst hreplies; subst hstore; subst hbytes
    exact .nil store₀ bytes
  | cons kind rest ih =>
    simp [wireReplay, bind, Option.bind] at h
    match hstep : decodeStep limits kind store₀ bytes with
    | none => simp [hstep] at h
    | some (reply, next, restBytes) =>
      simp [hstep] at h
      match hrec : wireReplay limits next restBytes rest with
      | none => simp [hrec, bind, Option.bind] at h
      | some (tailReplies, final, remaining) =>
        simp [hrec] at h
        obtain ⟨hreplies, hfinal, hremaining⟩ := h
        subst hreplies; subst hfinal; subst hremaining
        have tailSpec := ih hrec
        unfold decodeStep at hstep
        match hread : Silmaril.Servers.Redis.Wire.readFrame bytes with
        | Except.error _ => simp [hread] at hstep
        | Except.ok (argv, frameRest) =>
          simp [hread] at hstep
          obtain ⟨wire, hframe, hbytes⟩ :=
            (Silmaril.Servers.Redis.Wire.readFrame_iff bytes argv frameRest).mp hread
          cases kind with
          | xadd now =>
            match hdec : Silmaril.Servers.Redis.StreamArgv.ClockedGenerated.decode argv with
            | some (Except.ok cmd) =>
              simp [hdec] at hstep
              obtain ⟨hreply, hnext, hrest⟩ := hstep
              subst hreply; subst hnext; subst hrest
              exact .xadd ⟨wire, argv, hframe, hbytes, hdec⟩ rfl tailSpec
            | some (Except.error _) => simp [hdec] at hstep
            | none => simp [hdec] at hstep
          | legacy =>
            match hdec : Silmaril.Servers.Redis.WireHistory.decode argv with
            | Except.ok request =>
              match hleg : legacyStep limits store₀ request with
              | some (legReply, legNext) =>
                simp [hdec, hleg] at hstep
                obtain ⟨hreply, hnext, hrest⟩ := hstep
                subst hreply; subst hnext; subst hrest
                exact .legacy ⟨wire, argv, hframe, hbytes, hdec⟩
                  (legacyStep_sound hleg) tailSpec
              | none => simp [hdec, hleg] at hstep
            | Except.error _ => simp [hdec] at hstep

end Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedReplay.Mixed

end
