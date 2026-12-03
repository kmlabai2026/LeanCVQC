import Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState
import Theorems.Lem_QSampVerif_ProtocolCCZUseReplies

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval GardenHose CCZInjection

/-- Physical read and write placements together with the original keys of
those same selected packet rows. -/
structure NativeCCZPlacedUse (v reads writes ambient : ℕ) (roster : List Str) where
  read : Fin reads × Fin (3*7^v) ↪ Fin ambient
  write : Fin writes × Fin (3*7^v) ↪ Fin ambient
  readOrigin : Fin reads → NativeRosterKeyOrigin v roster
  writeOrigin : Fin writes → NativeRosterKeyOrigin v roster

namespace NativeCCZPlacedUse

variable {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)

def code : Str := cczPlacedKeyContext P.read P.readOrigin P.write P.writeOrigin

def input (context : Str) (s : NativeCCZKeyState v) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,s.verifierState.code]

def controlInput (context : Str) (s : NativeCCZKeyState v) (index : ℕ) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,s.verifierState.code,unary index]

noncomputable def readKeys (s : NativeCCZKeyState v) : RegisterKeys v reads := s.live P.read P.readOrigin

noncomputable def writeKeys (s : NativeCCZKeyState v) : RegisterKeys v writes := s.live P.write P.writeOrigin

def applyPatch (state : NativeCCZKeyState v) (patch : Option (RegisterKeys v writes)) : Option (NativeCCZKeyState v) :=
  patch.map (state.writePads (packetKeyAddress P.write (by positivity)))

end NativeCCZPlacedUse

noncomputable def nativeCCZAuthenticatedHKeys {v reads : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v reads)
    (a b : Fin reads) (output : Pad (Positions v)) (raw : Str) : Option (RegisterKeys v 1) :=
  if 2*(3*7^v) ≤ raw.length then
    (decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
      fun bits _ => absorbLogicalFrame π output bits.1 bits.2
  else none

noncomputable def nativeCCZAuthenticatedControlledKeys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 16) (outputs : RegisterKeys v 5) (raw : Str) (decoded : Bool) : Option (RegisterKeys v 5) :=
  if 16*(3*7^v) ≤ raw.length then
    (decodeBellPairs v 8 π (fun j => keys (bellReadAddressPair j 0)) (fun j => keys (bellReadAddressPair j 1))
      (nativeBellRawPair (fun i => raw.getD i.val false))).map fun labels =>
      let i := layerReports tracks (splitLayerLabels split labels).1
      let o := layerReports tracks (splitLayerLabels split labels).2
      let ready := updateOutputKeys tracks π (fun j : Fin 4 => outputs j.castSucc) (gadgetOutputFrames cnotFrameUpdate decoded i o)
      let correction := nativeCCZPauliCorrection g decoded
      fun j => if h : j.val < 4 then ready ⟨j.val,h⟩ else absorbLogicalFrame π (outputs 4) correction.1 correction.2
  else none

noncomputable def nativeCCZAuthenticatedControl {v : ℕ} (B : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (key : Pad (Positions v)) (raw : Str) (order : Bool) : Option (Bool × Bool) :=
  if 3*7^v ≤ raw.length then
    (B.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)).map fun c => (c,xor c order)
  else none

/-- Process the actual H reply after its native command's prelude. The
retained resource row receives the decoded logical frame. -/
theorem nativeCCZUseHadamardStep_polytime (reads : ℕ) (a b : Fin reads) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads 1 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool),
      s.pads.length = ambient →
      f (P.input (cczUseReplyContext π raw decoded order) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseHadamardReply_polytime reads a b
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := reads) (writes := 1) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order hLen
  let context := cczUseReplyContext π raw decoded order
  let patch := nativeCCZAuthenticatedHKeys π (P.readKeys s) a b (P.writeKeys s 0) raw
  have hWrite : P.writeKeys s = ![P.writeKeys s 0] := by funext r; fin_cases r; rfl
  have hCheckAt : check (tup [context,nativePacketKeys (P.readKeys s),nativePacketKeys (P.writeKeys s)]) =
      encOpt (patch.map nativePacketKeys) := by
    have hc' := hc π (P.readKeys s) (P.writeKeys s 0) raw decoded order
    rw [← hWrite] at hc'
    rw [hc']
    unfold patch nativeCCZAuthenticatedHKeys
    split
    · rw [Option.map_map]
      rfl
    · rfl
  have hStep := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hCheckAt
  change f (P.input context s) = encOpt ((P.applyPatch s patch).map _) at ⊢
  change f (P.input context s) = _ at hStep
  rw [hStep]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

theorem nativeCCZUseControlledStep_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (g : Fin 3) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 16 5 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool),
      s.pads.length = ambient →
      f (P.input (cczUseReplyContext π raw decoded order) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedControlledKeys split tracks g π
          (P.readKeys s) (P.writeKeys s) raw decoded)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseControlledReply_polytime split tracks g
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := 16) (writes := 5) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order hLen
  let context := cczUseReplyContext π raw decoded order
  let input := P.readKeys s
  let output := P.writeKeys s
  let patch := nativeCCZAuthenticatedControlledKeys split tracks g π input output raw decoded
  have hCheckAt : check (tup [context,nativePacketKeys input,nativePacketKeys output]) = encOpt (patch.map nativePacketKeys) := by
    rw [hc]
    unfold patch nativeCCZAuthenticatedControlledKeys
    split
    · unfold nativeControlledCNOTResult
      simp only [Option.map_map,Function.comp_def]
      apply congrArg encOpt
      apply congrArg (fun f => _root_.Option.map f _)
      funext labels
      have hOutput : (fun j : Fin 4 => output (Fin.castLE (by decide) j)) = (fun j : Fin 4 => output j.castSucc) := by
        funext j
        exact congrArg output (Fin.ext rfl)
      simp [nativePacketKeys,tup,List.append_assoc,hOutput]
    · rfl
  have hStep := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hCheckAt
  change f (P.input context s) = encOpt ((P.applyPatch s patch).map _) at ⊢
  change f (P.input context s) = _ at hStep
  rw [hStep]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

theorem nativeCCZUseDirectStep_polytime (B : MeasurementBasis) (reads : ℕ) (measured : Fin reads) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads 0 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str) (decoded order : Bool) (index : ℕ),
      s.pads.length = ambient → index < s.controls.length →
      f (P.controlInput (cczUseReplyContext π raw decoded order) s index) =
        encOpt ((nativeCCZAuthenticatedControl B π (P.readKeys s measured) raw order).map fun bits =>
          (s.writeControl index [bits.1,bits.2]).verifierState.code) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZUseControlReply_polytime B reads measured
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedControl_polytime (reads := reads) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw decoded order index hLen hIndex
  refine h P.read P.readOrigin P.write P.writeOrigin s (cczUseReplyContext π raw decoded order) index _ hLen hIndex ?_
  rw [hc]
  unfold nativeCCZAuthenticatedControl
  split
  · change nativeCCZControlCode order (B.decode v π (P.readKeys s measured)
      (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)) = _
    cases B.decode v π (P.readKeys s measured) (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0) <;> rfl
  · rfl

end QSampVerif.TriorthogonalCCZ
