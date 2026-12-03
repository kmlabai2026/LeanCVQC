import Theorems.Lem_QSampVerif_HNMeasuredProjectorTransfer

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def bellPairMask (shifted : Bool) (i : Fin (bellCount 9 shifted)) : Qubits 9 :=
  let pair := bellRows 9 shifted i
  fun j => xor (coordinateMask pair.1 j) (coordinateMask pair.2 j)

def bellRecordedBit (shifted component : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  lab.getD (component.toNat * bellCount 9 shifted + i.val) false

theorem bellPairMask_reads {w : ℕ} (shifted : Bool) (i : Fin (bellCount 9 shifted)) (raw : Str) (hOut : 9 ≤ w) :
    parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw =
      xor (raw.getD (bellRows 9 shifted i).1.val false) (raw.getD (bellRows 9 shifted i).2.val false) := by
  let p := bellRows 9 shifted i
  have hDot (a : Qubits 9) (j : Fin 9) : dotBits a (coordinateMask j) = a j := by
    have he : dotBits a (coordinateMask j) = dotBits (coordinateMask j) a := by
      unfold dotBits
      exact Finset.sum_congr rfl fun i _ => Bool.and_comm _ _
    rw [he, dotBits_coordinate_left]
  change parityReport ((reportMask (w := w) (fun j => xor (coordinateMask p.1 j) (coordinateMask p.2 j))).map Fin.val) raw = _
  rw [reportMask_parity_xor, reportMask_parity_eq_dot (coordinateMask p.1) raw hOut,
    reportMask_parity_eq_dot (coordinateMask p.2) raw hOut, hDot, hDot]

private theorem bellTrial_report_check {w : ℕ} (shifted component : Bool) (i : Fin (bellCount 9 shifted))
    (lab raw : Str) (hOut : 9 ≤ w) (h : (bellBasis 9 shifted component).acceptsReport lab raw = true) :
    parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw = bellRecordedBit shifted component i lab := by
  let p := bellRows 9 shifted i
  let index := component.toNat * bellCount 9 shifted + i.val
  have hi : index < 2 * bellCount 9 shifted := by
    have ht := i.isLt
    cases component
    · change 0 * bellCount 9 shifted + i.val < 2 * bellCount 9 shifted
      omega
    · change 1 * bellCount 9 shifted + i.val < 2 * bellCount 9 shifted
      omega
  unfold Trial.acceptsReport Trial.accepts at h
  rw [Bool.and_eq_true] at h
  have hc := of_decide_eq_true h.2 i
  change xor ((raw.take 9).getD p.1.val false) ((raw.take 9).getD p.2.val false) =
    (lab.take (2 * bellCount 9 shifted)).getD index false at hc
  rw [reportPrefix_getD raw p.1.val 9 p.1.isLt, reportPrefix_getD raw p.2.val 9 p.2.isLt,
    reportPrefix_getD lab index _ hi] at hc
  rw [bellPairMask_reads shifted i raw hOut]
  exact hc

/-- A literal X/X or Z/Z Bell comparison certifies the corresponding
projector of the exact signed representation on every first report. -/
theorem bellCoordinateProjection_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted component : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q : Question 9 := .bell shifted
    let W := if component then Z else X
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let T := minusSectorAction (A := Qubits n) (pauliAxisWord W (bellPairMask shifted i))
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      bellRecordedBit shifted component i (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤
      3005000000002 * sourceLocalLoss bits ε η + 751100000000 * η := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .bell shifted
  let W := if component then Z else X
  let trial := bellBasis 9 shifted component
  let V := sourceSignedDilation B j
  let mask := bellPairMask shifted i
  let T := minusSectorAction (A := Qubits n) (pauliAxisWord W mask)
  let read := parityReport ((reportMask (w := B.outW.length) mask).map Fin.val)
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    bellRecordedBit shifted component i (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let δ := sourceLocalLoss bits ε η
  let rigidity := 6010000000000 * δ + 1502200000000 * η
  let ψ := runLayered prep (zeroState n)
  let msg := trial.second.code
  have hFit : q.jointSize ≤ 3 := Nat.zero_le _
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity :=
    sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb wire hOut q hFit j W mask
  have hLoss : bornWeight ψ - (trial.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun k => k.elim0)
    let c : SourceTestCoins := { seed with item := 1, pairing := shifted, component := component }
    exact ⟨c, by change (1 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le trial S κ L ℓ first B ψ decode (fun a z =>
    decide (read z = bellRecordedBit shifted component i a)) (fun a z h =>
      decide_eq_true (bellTrial_report_check shifted component i a z hOut h))
  have hLen : (trial.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hFit
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  have h := sourceMeasuredProjection_missing_le S κ L first B prep q msg read T V (sourceSignedDilation_isometry B j)
    label rigidity δ hRigid (hMiss.trans hLoss)
  dsimp only at h
  change _ ≤ 3005000000002 * δ + 751100000000 * η
  exact h.trans (by dsimp only [rigidity]; linarith)

end QSampVerif.HNTest
