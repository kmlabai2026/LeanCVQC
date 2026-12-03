import Theorems.Lem_QSampVerif_HNBellSignRepresentation
import Theorems.Lem_QSampVerif_HNChshSignSoundness
import Theorems.Lem_QSampVerif_HNEdgeSignProxy
import Theorems.Lem_QSampVerif_HNSignChain

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def bellEdgeSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  let δ := sourceLocalLoss bits ε η
  6 * (24040000000016 * δ + 6008800000000 * η) +
    2 * pureRigidityLoss bits ε η + 2 * mixedRigidityLoss bits ε η + 16 * δ

noncomputable def adjacentSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  16 * bellEdgeSignLoss bits ε η + 6000 * parityWordLoss bits ε η 4 + 400 * η

noncomputable def firstSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  18 * pureRigidityLoss bits ε η + 16 * sourceLocalLoss bits ε η + 44 * η +
    192 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)

noncomputable def globalSignLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  256 * firstSignLoss bits ε η + 510 * adjacentSignLoss bits ε η

private theorem adjacentSignLoss_nonneg (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ adjacentSignLoss bits ε η := by
  have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
  have hPure : 0 ≤ pureRigidityLoss bits ε η := by unfold pureRigidityLoss; positivity
  have hWord (k : ℕ) : 0 ≤ parityWordLoss bits ε η k := by unfold parityWordLoss; positivity
  have hMixed : 0 ≤ mixedRigidityLoss bits ε η := by
    have hWord5 := hWord 5
    unfold mixedRigidityLoss mixedBasisDecompositionLoss
    positivity
  have hBell : 0 ≤ bellEdgeSignLoss bits ε η := by dsimp only [bellEdgeSignLoss]; positivity
  have hWord4 := hWord 4
  unfold adjacentSignLoss
  positivity

theorem globalSignLoss_nonneg (bits : ℕ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    0 ≤ globalSignLoss bits ε η := by
  have hA : 0 ≤ firstSignLoss bits ε η := by unfold firstSignLoss pureRigidityLoss sourceLocalLoss; positivity
  have hB := adjacentSignLoss_nonneg bits ε η hε hη
  unfold globalSignLoss
  positivity

private theorem bellRows_cover_adjacent (i : Fin 8) :
    ∃ (shifted : Bool) (j : Fin (bellCount 9 shifted)),
      bellRows 9 shifted j = (i.castSucc, i.succ) := by
  revert i
  decide

private theorem controlProjection_complement_scale {A : Type*} [DecidableEq A] (M : Matrix A A ℂ) :
    M - 1 = (-2 : ℂ) • (1 - controlProjection M false) := by
  simp only [controlProjection, show answerSign false = 1 from rfl, one_smul]
  module

/-- Each edge in either original brick-wall matching constrains the
product of its two coordinate signs on every literal source question. -/
theorem sourceAdjacentSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (i : Fin 8) :
    let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
    refMass (sourceQuestionDensity S κ L first prep q)
      ((U i.castSucc *ₘ U i.succ - 1) *ₘ sourceSignedDilation B anchor) ≤ adjacentSignLoss bits ε η := by
  obtain ⟨shifted, row, hRow⟩ := bellRows_cover_adjacent i
  let V := sourceSignedDilation B anchor
  let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
  let T := edgeSignReference (A := Qubits n) i.castSucc i.succ
  let R := sourceBellEdgeSigns (Qubits n) shifted row
  let q' (b : Bool) : Question 9 := if b then .bell shifted else q
  have hFit' (b : Bool) : (q' b).jointSize ≤ 3 := by
    cases b
    · exact hFit
    · change (Question.bell shifted : Question 9).jointSize ≤ 3
      cases shifted <;> decide
  have hSub : T = 1 - R := by
    unfold T
    rw [edgeSignReference_eq_groupSum]
    have h := sourceBellEdgeSigns_complement (Qubits n) shifted row
    dsimp only at h
    rw [hRow] at h
    rw [← h, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hBell : refMass (sourceQuestionDensity S κ L first prep (.bell shifted)) (T *ₘ V) ≤ bellEdgeSignLoss bits ε η := by
    unfold bellEdgeSignLoss
    rw [hSub, sourceQuestionDensity_mass]
    exact sourceBellEdgeSigns_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut anchor shifted row
  have hSwitch := edgeSignReference_switch_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q' hFit' anchor i.castSucc i.succ
  change refMass (sourceQuestionDensity S κ L first prep q) (T *ₘ V) ≤
    4 * refMass (sourceQuestionDensity S κ L first prep (.bell shifted)) (T *ₘ V) +
      1500 * parityWordLoss bits ε η 4 + 100 * η at hSwitch
  have hOp : U i.castSucc *ₘ U i.succ - 1 = (-2 : ℂ) • T := by
    change U i.castSucc * U i.succ - 1 = (-2 : ℂ) • T
    rw [hSub]
    have hr : R = controlProjection (U i.castSucc * U i.succ) false := by
      unfold R sourceBellEdgeSigns
      simp only [hRow]
      rfl
    rw [hr]
    exact controlProjection_complement_scale _
  have hMat : ((-2 : ℂ) • T) *ₘ V = (-2 : ℂ) • (T *ₘ V) :=
    Matrix.smul_mul (-2 : ℂ) T V
  have hMass : refMass (sourceQuestionDensity S κ L first prep q) ((-2 : ℂ) • (T *ₘ V)) =
      4 * refMass (sourceQuestionDensity S κ L first prep q) (T *ₘ V) := by
    convert sourceDensity_operator_real_smul S κ L first prep q (-2) (T *ₘ V) using 1 <;> norm_num
  change refMass (sourceQuestionDensity S κ L first prep q) ((U i.castSucc *ₘ U i.succ - 1) *ₘ V) ≤ _
  rw [hOp, hMat, hMass]
  unfold adjacentSignLoss
  linarith only [hBell, hSwitch]

/-- The encrypted CHSH anchor and the two encrypted brick-wall matchings
make all nine exact signs positive, on every literal source question. -/
theorem sourceCoordinateSign_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor i : Fin 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (((signedCoordinateAxes (Qubits n) i).axisSign - 1) *ₘ sourceSignedDilation B anchor) ≤ globalSignLoss bits ε η := by
  let U (j : Fin 9) := (signedCoordinateAxes (Qubits n) j).axisSign
  let a := firstSignLoss bits ε η
  let b := adjacentSignLoss bits ε η
  have ha : 0 ≤ a := by unfold a firstSignLoss pureRigidityLoss sourceLocalLoss; positivity
  have hb : 0 ≤ b := adjacentSignLoss_nonneg bits ε η hε hη
  have hAnchor := sourceFirstCoordinateSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit anchor
  have hEdge := sourceAdjacentSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit anchor
  have h := sourceSignChain_error_le S κ L first prep q (sourceSignedDilation B anchor) U
    (fun j => ExactCoordinateAxes.axisSign_adjoint _) (fun j => ExactCoordinateAxes.axisSign_square _) a b hAnchor hEdge i
  have hPow : (2 : ℝ)^i.val ≤ 256 := by
    have hi := i.isLt
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i.val ≤ 8 by omega)
    norm_num at hp
    exact hp
  refine h.trans ?_
  have hA := mul_le_mul_of_nonneg_right hPow ha
  have hB : 2 * ((2 : ℝ)^i.val - 1) * b ≤ 510 * b := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hPow]) hb
  exact add_le_add hA hB

end QSampVerif.HNTest
