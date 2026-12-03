import Theorems.Lem_QSampVerif_ProtocolCCZUseStatePatch
import Theorems.Lem_QSampVerif_ProtocolCCZReplayCapacity

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval

/-- The typed replay tracks the actual Pauli pads, while the verifier
implementation stores their packed physical bit strings. -/
structure NativeCCZKeyState (v : ℕ) where
  pads : List (Option (Pad (Positions v)))
  controls : List Str

namespace NativeCCZKeyState

variable {v : ℕ}

private def padCode : Option (Pad (Positions v)) → Str
  | none => []
  | some p => nativePacketKey p

def verifierState (s : NativeCCZKeyState v) : NativeCCZVerifierState :=
  ⟨s.pads.map padCode,s.controls⟩

def initial (wires nodes : ℕ) : NativeCCZKeyState v := ⟨List.replicate wires none,List.replicate (42*nodes) []⟩

theorem initial_verifierState (wires nodes : ℕ) :
    (initial (v := v) wires nodes).verifierState = NativeCCZVerifierState.initial wires nodes := by
  simp [initial,verifierState,NativeCCZVerifierState.initial,padCode]

noncomputable def live {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) :
    Pad (Positions v) :=
  let o := origin r
  (s.pads[packetKeyAddress place (by positivity) r]?.getD none).getD
    (nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row)

theorem live_verifierState {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) (r : Fin roles) :
    cczLiveKeys s.verifierState place origin r = nativePacketKey (s.live place origin r) := by
  let atWire := packetKeyAddress place (by positivity) r
  change (if ((s.pads.map padCode)[atWire]?.getD []).isEmpty then (origin r).initial else (s.pads.map padCode)[atWire]?.getD []) = _
  rw [List.getElem?_map]
  change (if ((s.pads[atWire]?.map padCode).getD []).isEmpty then (origin r).initial else (s.pads[atWire]?.map padCode).getD []) =
    nativePacketKey ((s.pads[atWire]?.getD none).getD (nativePreparedPacketKeys (origin r).kind v
      (origin r).bank (origin r).first (origin r).height (origin r).row))
  cases h : s.pads[atWire]? with
  | none => rfl
  | some p =>
    cases p with
    | none => rfl
    | some key =>
      have hLen : (nativePacketKey key).length ≠ 0 := by rw [nativePacketKey_length]; omega
      have hEmpty : (nativePacketKey key).isEmpty = false := by
        cases hk : nativePacketKey key with
        | nil => exact (hLen (by simp [hk])).elim
        | cons b tail => rfl
      simp [padCode,hEmpty]

theorem liveKeys_code {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster) :
    tup (List.ofFn (cczLiveKeys s.verifierState place origin)) = nativePacketKeys (s.live place origin) :=
  congrArg (tup ∘ List.ofFn) (funext (s.live_verifierState place origin))

def writePads {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    NativeCCZKeyState v :=
  {s with pads := nativePadSlotsWrite indices (fun r => some (keys r)) s.pads}

theorem writePads_length {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).pads.length = s.pads.length := by
  have hFold (rs : List (Fin roles)) (pads : List (Option (Pad (Positions v)))) :
      (rs.foldl (fun table r => table.set (indices r) (some (keys r))) pads).length = pads.length := by
    induction rs generalizing pads with
    | nil => rfl
    | cons r rest ih => rw [List.foldl_cons,ih,List.length_set]
  exact hFold (List.finRange roles) s.pads

/-- Reading a patched actual physical row gives its new typed pad, even
when the accepted preparation record still contains the original pad. -/
theorem writePads_live {roles ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (origin : Fin roles → NativeRosterKeyOrigin v roster)
    (keys : RegisterKeys v roles) (hLen : s.pads.length = ambient) (r : Fin roles) :
    (s.writePads (packetKeyAddress place (by positivity)) keys).live place origin r = keys r := by
  let positive : 0 < 3*7^v := by positivity
  let addr := packetKeyAddress place positive
  let updated := s.writePads addr keys
  have hFit : addr r < s.pads.length := by rw [hLen]; exact (place (r,⟨0,positive⟩)).isLt
  have hNext : addr r < updated.pads.length := by rw [writePads_length]; exact hFit
  have hAt : updated.pads[addr r]? = some (some (keys r)) := by
    rw [List.getElem?_eq_getElem hNext]
    exact congrArg some (nativePadSlotsWrite_read addr (packetKeyAddress_injective place positive) _ _ r hFit)
  change (updated.pads[addr r]?.getD none).getD _ = _
  rw [hAt]
  rfl

/-- The patch preserves every other live packet and its original fallback
record. This also applies to packets in a different native invocation. -/
theorem writePads_live_away {reads writes ambient : ℕ} {roster : List Str} (s : NativeCCZKeyState v)
    (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (origin : Fin reads → NativeRosterKeyOrigin v roster)
    (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (keys : RegisterKeys v writes)
    (hLen : s.pads.length = ambient) (r : Fin reads)
    (hAway : ∀ w, packetKeyAddress write (by positivity) w ≠ packetKeyAddress read (by positivity) r) :
    (s.writePads (packetKeyAddress write (by positivity)) keys).live read origin r = s.live read origin r := by
  let positive : 0 < 3*7^v := by positivity
  let addr := packetKeyAddress read positive r
  let slots := packetKeyAddress write positive
  let updated := s.writePads slots keys
  have hFit : addr < s.pads.length := by rw [hLen]; exact (read (r,⟨0,positive⟩)).isLt
  have hNext : addr < updated.pads.length := by rw [writePads_length]; exact hFit
  have hAt : updated.pads[addr]? = s.pads[addr]? := by
    rw [List.getElem?_eq_getElem hNext,List.getElem?_eq_getElem hFit]
    exact congrArg some (nativePadSlotsWrite_retains slots _ _ addr hFit hAway)
  change (updated.pads[addr]?.getD none).getD _ = (s.pads[addr]?.getD none).getD _
  rw [hAt]

theorem writePads_verifierState {roles : ℕ} (s : NativeCCZKeyState v) (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).verifierState =
      {s.verifierState with pads := nativePadStoreWrite indices (fun r => nativePacketKey (keys r)) s.verifierState.pads} := by
  have hFold (rs : List (Fin roles)) (pads : List (Option (Pad (Positions v)))) :
      (rs.foldl (fun table r => table.set (indices r) (some (keys r))) pads).map padCode =
        rs.foldl (fun table r => table.set (indices r) (nativePacketKey (keys r))) (pads.map padCode) := by
    induction rs generalizing pads with
    | nil => rfl
    | cons r rest ih => rw [List.foldl_cons,List.foldl_cons,ih,List.map_set]; rfl
  change NativeCCZVerifierState.mk _ s.controls = NativeCCZVerifierState.mk _ s.controls
  exact congrArg (fun p => NativeCCZVerifierState.mk p s.controls) (hFold (List.finRange roles) s.pads)

def writeControl (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) : NativeCCZKeyState v :=
  {s with controls := s.controls.set i bits}

theorem writeControl_verifierState (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) :
    (s.writeControl i bits).verifierState = {s.verifierState with controls := s.verifierState.controls.set i bits} := rfl

theorem verifierState_fits (s : NativeCCZKeyState v) (wires nodes : ℕ) (hp : s.pads.length = wires)
    (hc : s.controls.length = 42*nodes) (hWidth : ∀ c ∈ s.controls,c.length ≤ 2) :
    s.verifierState.Fits wires nodes (3*7^v) := by
  refine ⟨by simpa [verifierState] using hp,hc,?_,hWidth⟩
  intro k hk
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hk
  cases p with
  | none => simp [padCode]
  | some p => exact (nativePacketKey_length p).le

end NativeCCZKeyState

/-- Apply a decoded typed pad patch and maintain the exact serialized
state consumed by every later command and reply. -/
theorem nativeCCZApplyTypedPatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (write : Fin writes × Fin (3*7^v) ↪ Fin ambient) (writeOrigin : Fin writes → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (context : Str) (patch : Option (RegisterKeys v writes)), state.pads.length = ambient →
      check (tup [context,nativePacketKeys (state.live read readOrigin),nativePacketKeys (state.live write writeOrigin)]) =
        encOpt (patch.map nativePacketKeys) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin write writeOrigin,context,state.verifierState.code]) =
        encOpt (patch.map fun keys => (state.writePads (packetKeyAddress write (by positivity)) keys).verifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZApplyUsePatch_polytime (reads := reads) (writes := writes) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster read readOrigin write writeOrigin state context patch hLen hAt
  let keys (a : RegisterKeys v writes) (r : Fin writes) := nativePacketKey (a r)
  have hRead := state.liveKeys_code read readOrigin
  have hWrite := state.liveKeys_code write writeOrigin
  have hLength : state.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hResult := h read readOrigin write writeOrigin state.verifierState context (patch.map keys) hLength (by
    rw [hRead,hWrite,hAt,Option.map_map]
    rfl)
  rw [hResult,Option.map_map]
  cases patch with
  | none => rfl
  | some a =>
    rw [Option.map_some,Option.map_some,state.writePads_verifierState]
    rfl

/-- A decoded native control stores exactly the two private/public bits
on its original chronological cell. -/
theorem nativeCCZApplyTypedControl_polytime {reads : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str}
      (read : Fin reads × Fin (3*7^v) ↪ Fin ambient) (readOrigin : Fin reads → NativeRosterKeyOrigin v roster)
      (retired : Fin 0 × Fin (3*7^v) ↪ Fin ambient) (noWrites : Fin 0 → NativeRosterKeyOrigin v roster)
      (state : NativeCCZKeyState v) (context : Str) (cell : ℕ) (control : Option (Bool × Bool)), state.pads.length = ambient →
      cell < state.controls.length →
      check (tup [context,nativePacketKeys (state.live read readOrigin)]) = encOpt (control.map fun bits => [bits.1,bits.2]) →
      f (tup [unary (3*7^v),tup roster,cczPlacedKeyContext read readOrigin retired noWrites,context,state.verifierState.code,unary cell]) =
        encOpt (control.map fun bits => (state.writeControl cell [bits.1,bits.2]).verifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZApplyControlPatch_polytime (reads := reads) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster read readOrigin retired noWrites state context cell control hLen hCell hAt
  have hKeys := state.liveKeys_code read readOrigin
  have hLength : state.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hResult := h read readOrigin retired noWrites state.verifierState context cell
    (control.map fun bits => [bits.1,bits.2]) hLength hCell (by rwa [hKeys])
  rw [hResult,Option.map_map]
  rfl

end QSampVerif.TriorthogonalCCZ
