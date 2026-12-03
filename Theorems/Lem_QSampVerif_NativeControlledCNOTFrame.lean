import Theorems.Lem_QSampVerif_NativeAuthenticatedBellReply
import Theorems.Lem_QSampVerif_NativeLogicalFrame
import Theorems.Lem_QSampVerif_CCZUseKeyTrajectory

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.GardenHose

open QAlgorithms QAlgorithms.Complexity PauliBinary TrapCode HonestSourceEval UnaryTupleArithmetic
  TriorthogonalCCZ

/-- Address in the first or second Bell layer, followed by its track and
wire. The upper output always uses the input's original upper correction. -/
private abbrev BellAddress := Bool × Bool × Fin 2

private def bellAddressIndex (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (a : BellAddress) : Fin 8 :=
  split.symm (if a.1 then .inr (track.symm a.2) else .inl (track.symm a.2))

private def bellAxis (phase : Bool) (b : BellLabel) : Bool := if phase then b.1 else b.2

/-- Two Bell outcomes are always added. The active CNOT track contributes
one extra outcome to the phase on its control or the shift on its target. -/
private def cnotCorrectionSources (c phase side : Bool) (wire : Fin 2) : BellAddress × BellAddress × Option BellAddress :=
  ((true, xor side c, wire),(false,side,wire),
    if side ≠ c ∧ wire = (if phase then 0 else 1) then some (false,side,if phase then 1 else 0) else none)

private def cnotCorrectionBit (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (c phase side : Bool) (wire : Fin 2) (labels : Fin 8 → BellLabel) : Bool :=
  let sites := cnotCorrectionSources c phase side wire
  let bit (a : BellAddress) := bellAxis phase (labels (bellAddressIndex split track a))
  xor (bit sites.1) (xor (bit sites.2.1) ((sites.2.2.map bit).getD false))

private def padDigit (a : Bool) : ZMod 2 := if a then 1 else 0

private theorem bitsEquiv_symm_digit {n : ℕ} (x : Qubits n) (i : Fin n) :
    (bitsEquiv n).symm x i = padDigit (x i) := rfl

private theorem digit_sum (a b : Bool) : decide (padDigit a + padDigit b = 1) = xor a b := by decide +revert
private theorem digit_sum_three (a b c : Bool) :
    decide (padDigit a + (padDigit b + padDigit c) = 1) = xor a (xor b c) := by decide +revert

private theorem controlledCNOTFrameBits_eq (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (labels : Fin 8 → BellLabel) (c phase side : Bool) (wire : Fin 2) :
    let i := layerReports track (splitLayerLabels split labels).1
    let o := layerReports track (splitLayerLabels split labels).2
    let frames := gadgetOutputFrames cnotFrameUpdate c i o
    cnotCorrectionBit split track c phase side wire labels =
      trackBitsEquiv track (if phase then frames.1 else frames.2) (track.symm (side,wire)) := by
  dsimp only
  cases c <;> cases phase <;> cases side <;> fin_cases wire <;>
    simp [cnotCorrectionBit,cnotCorrectionSources,bellAxis,bellAddressIndex,gadgetOutputFrames,
      upperReports,lowerReports,cnotFrameUpdate,bundleCNOTWord,addFrame,
      trackBitsEquiv,trackWordEquiv,layerReports,splitLayerLabels,bitsOfZMod,bitsEquiv_symm_digit,
      Matrix.vecHead,Matrix.vecTail,digit_sum,digit_sum_three]

private theorem controlledCNOTCorrectionBit_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (track : Fin 4 ≃ Bool × Fin 2) (c phase side : Bool) (wire : Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ labels : Fin 8 → BellLabel,
      f (tup (List.ofFn fun i => nativeBellLabelCode (some (labels i)))) =
        [cnotCorrectionBit split track c phase side wire labels] := by
  let sites := cnotCorrectionSources c phase side wire
  let pickBit (w : Str) : Str := [w.getD (if phase then 1 else 2) false]
  obtain ⟨bit,hBit,hb⟩ := FiniteStateReadout.bounded_polytime 3 pickBit
  obtain ⟨parity,hParity,hp⟩ := FiniteStateReadout.bounded_polytime 3
    (fun w : Str => [xor (w.getD 0 false) (xor (w.getD 1 false) (w.getD 2 false))])
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let read (a : BellAddress) := bit ∘ field (bellAddressIndex split track a)
  have hRead (a : BellAddress) : PolyTimeComputable (read a) := hBit.comp (hField _)
  let zero := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let extra := (sites.2.2.map read).getD zero
  have hExtra : PolyTimeComputable extra := by
    dsimp only [extra]
    cases sites.2.2 with
    | none => exact hZero
    | some a => exact hRead a
  refine ⟨fun w => parity (read sites.1 w ++ read sites.2.1 w ++ extra w),
    hParity.comp (((hRead sites.1).append (hRead sites.2.1)).append hExtra),?_⟩
  intro labels
  let table (j : Fin 8) := nativeBellLabelCode (some (labels j))
  let w := tup (List.ofFn table)
  let readValue (a : BellAddress) := bellAxis phase (labels (bellAddressIndex split track a))
  have hAt (a : BellAddress) : read a w = [readValue a] := by
    change bit (field (bellAddressIndex split track a) w) = _
    rw [hF _ table,hb _ (by simp [table,nativeBellLabelCode])]
    cases phase <;> rfl
  have hEx : extra w = [(sites.2.2.map readValue).getD false] := by
    dsimp only [extra]
    cases h : sites.2.2 with
    | none => simp [zero,StringTransducers.rewriteBits]
    | some a => exact hAt a
  change parity (read sites.1 w ++ read sites.2.1 w ++ extra w) = _
  rw [hAt,hAt,hEx,hp _ (by simp)]
  rfl

/-- All four output keys use the original controlled-CNOT frame, with the
phase and shift outcomes applied to their corresponding Pauli masks. -/
theorem nativeControlledCNOTKeys_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (track : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 4) (labels : Fin 8 → BellLabel),
      let i := layerReports track (splitLayerLabels split labels).1
      let o := layerReports track (splitLayerLabels split labels).2
      f (tup [unary (7^v),wireList (List.ofFn (flatTrapPermutation π)),nativePacketKeys keys,
        tup (List.ofFn fun j => nativeBellLabelCode (some (labels j)))]) =
        nativePacketKeys (updateOutputKeys track π keys (gadgetOutputFrames cnotFrameUpdate c i o)) := by
  obtain ⟨frame,hFrame,hf⟩ := nativeAbsorbLogicalFrame_polytime
  choose correction hCorrection hC using (fun (a : Bool) (j : Fin 4) =>
    controlledCNOTCorrectionBit_polytime split track c a (track j).1 (track j).2)
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose key hKey hK using (fun j : Fin 4 => tupField_polytime j)
  let args (j : Fin 4) (w : Str) := tup [field 0 w,field 1 w,key j (field 2 w),
    correction false j (field 3 w),correction true j (field 3 w)]
  have hArgs (j : Fin 4) : PolyTimeComputable (args j) := by
    apply tuple_polytime [field 0,field 1,key j ∘ field 2,correction false j ∘ field 3,correction true j ∘ field 3]
    intro f hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact (hKey j).comp (hField 2)
    · exact (hCorrection false j).comp (hField 3)
    · exact (hCorrection true j).comp (hField 3)
  let out (j : Fin 4) := frame ∘ args j
  refine ⟨fun w => tup ((List.ofFn out).map fun f => f w),tuple_polytime (List.ofFn out) ?_,?_⟩
  · intro f hf'
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf'
    exact hFrame.comp (hArgs j)
  intro v π keys labels i o
  let frames := gadgetOutputFrames cnotFrameUpdate c i o
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let table := tup (List.ofFn fun j => nativeBellLabelCode (some (labels j)))
  let a : Fin 4 → Str := ![unary (7^v),perm,nativePacketKeys keys,table]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  have hField3 : field 3 w = table := hA 3
  have hAt (j : Fin 4) : out j w = nativePacketKey (updateOutputKeys track π keys frames j) := by
    have hKey' : key j (field 2 w) = nativePacketKey (keys j) :=
      (congrArg (key j) (hA 2)).trans (hK j (fun r => nativePacketKey (keys r)))
    have hBits (axis : Bool) : correction axis j (field 3 w) =
        [trackBitsEquiv track (if axis then frames.1 else frames.2) j] := by
      rw [hField3,hC axis j]
      have h := controlledCNOTFrameBits_eq split track labels c axis (track j).1 (track j).2
      change cnotCorrectionBit split track c axis (track j).1 (track j).2 labels =
        trackBitsEquiv track (if axis then frames.1 else frames.2) (track.symm (track j)) at h
      rw [Equiv.symm_apply_apply] at h
      exact congrArg (fun b : Bool => [b]) h
    change frame (tup [field 0 w,field 1 w,key j (field 2 w),correction false j (field 3 w),
      correction true j (field 3 w)]) = _
    rw [hA,hA,hKey',hBits,hBits]
    exact hf π (keys j) _ _
  change tup ((List.ofFn out).map fun f => f w) = nativePacketKeys (updateOutputKeys track π keys frames)
  simp only [List.map_ofFn,Function.comp_def,hAt]
  rfl

end QSampVerif.GardenHose
