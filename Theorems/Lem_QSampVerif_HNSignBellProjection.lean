import Theorems.Lem_QSampVerif_HNJointBellProjection
import Theorems.Lem_QSampVerif_HNMixedRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def signBellChecked (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  decide (bellRecordedBit shifted true i lab ≠ mixed)

def signBellExpected (shifted : Bool) (i : Fin (bellCount 9 shifted)) (lab : Str) : Bool :=
  !(xor (bellRecordedBit shifted false i lab) (bellRecordedBit shifted true i lab))

def signBellWord (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) : ExtendedPauli 9 :=
  if mixed then mixedAxisWord (alternatingGF 9) (bellPairMask shifted i) else pauliAxisWord G (bellPairMask shifted i)

private theorem signBellTrial_check {w : ℕ} (shifted mixed : Bool) (i : Fin (bellCount 9 shifted))
    (lab raw : Str) (hOut : 9 ≤ w) (h : (signConsistency 9 shifted mixed).acceptsReport lab raw = true) :
    (if signBellChecked shifted mixed i lab then
      decide (parityReport ((reportMask (w := w) (bellPairMask shifted i)).map Fin.val) raw = signBellExpected shifted i lab)
      else true) = true := by
  let p := bellRows 9 shifted i
  let count := bellCount 9 shifted
  let ix := false.toNat * count + i.val
  let iz := true.toNat * count + i.val
  have hx : ix < 2 * count := by
    have hi : i.val < count := i.isLt
    change 0 * count + i.val < 2 * count
    omega
  have hz : iz < 2 * count := by
    have hi : i.val < count := i.isLt
    change 1 * count + i.val < 2 * count
    omega
  by_cases hActive : bellRecordedBit shifted true i lab ≠ mixed
  · have hA : signBellChecked shifted mixed i lab = true := decide_eq_true hActive
    rw [hA, if_pos rfl]
    apply decide_eq_true
    unfold Trial.acceptsReport Trial.accepts at h
    rw [Bool.and_eq_true] at h
    have hTest := of_decide_eq_true h.2 i
    have hFirst : (signConsistency 9 shifted mixed).first.answerBits = 2 * count := rfl
    have hWidth : (signConsistency 9 shifted mixed).second.answerBits = 9 := by cases mixed <;> rfl
    rw [hFirst, hWidth] at hTest
    change ((lab.take (2 * count)).getD iz false ≠ mixed) →
      xor ((raw.take 9).getD p.1.val false) ((raw.take 9).getD p.2.val false) ≠
        xor ((lab.take (2 * count)).getD ix false) ((lab.take (2 * count)).getD iz false) at hTest
    rw [reportPrefix_getD lab _ _ hx, reportPrefix_getD lab _ _ hz,
      reportPrefix_getD raw _ _ p.1.isLt, reportPrefix_getD raw _ _ p.2.isLt] at hTest
    have he (b c : Bool) (hn : b ≠ c) : b = !c := by cases b <;> cases c <;> simp_all
    rw [bellPairMask_reads shifted i raw hOut]
    exact he _ _ (hTest hActive)
  · have hA : signBellChecked shifted mixed i lab = false := decide_eq_false hActive
    simp only [hA, Bool.false_eq_true, if_false]

/-- Each checked branch uses the verifier's original condition on the
decoded Z/Z bit. The mixed experiment checks exactly the complementary branches. -/
theorem signBellCoordinate_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted mixed : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let V := sourceSignedDilation B j
    let T := minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let rigidity := if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      let lab := decodedLabel S κ L ℓ r q decode
      if signBellChecked shifted mixed i lab then
        bornWeight (((1 - controlProjection T (signBellExpected shifted i lab)) *ₘ V) *ᵥ φ r) else 0) ≤
      rigidity / 2 + 2 * sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .bell shifted
  let msg := (signConsistency 9 shifted mixed).second.code
  let trial := signConsistency 9 shifted mixed
  let mask := bellPairMask shifted i
  let V := sourceSignedDilation B j
  let T := minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)
  let read := parityReport ((reportMask (w := B.outW.length) mask).map Fin.val)
  let pass (lab raw : Str) := if signBellChecked shifted mixed i lab then decide (read raw = signBellExpected shifted i lab) else true
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let label (r : R) := decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode
  let keep (r : R) := signBellChecked shifted mixed i (label r)
  let expect (r : R) := signBellExpected shifted i (label r)
  let δ := sourceLocalLoss bits ε η
  let rigidity := if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η
  let ψ := runLayered prep (zeroState n)
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  have hFit : q.jointSize ≤ 3 := Nat.zero_le _
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity := by
    cases mixed
    · exact sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut q hFit j G mask
    · exact sourceMixedParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        hHide hComb wire hOut q hFit j (alternatingGF 9) mask
  have hLoss : bornWeight ψ - (trial.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun k => k.elim0)
    let c : SourceTestCoins := { seed with item := 2, pairing := shifted, component := mixed }
    exact ⟨c, by change (2 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le trial S κ L ℓ first B ψ decode pass
    (fun a z h => signBellTrial_check shifted mixed i a z hOut h)
  have hLen : (trial.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hFit
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  have hFull : (∑ r : R, bornWeight ((1 - B.responseEffect msg (pass (label r))) *ᵥ φ r)) ≤ δ :=
    hMiss.trans hLoss
  have hEq (r : R) : bornWeight ((1 - B.responseEffect msg (pass (label r))) *ᵥ φ r) =
      if keep r then bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expect r))) *ᵥ φ r) else 0 := by
    cases he : keep r
    · have hp : pass (label r) = fun _ => true := by funext z; change (if keep r then _ else true) = _; simp [he]
      have hTrue : B.responseEffect msg (fun _ => true) = 1 := by
        simp [RoundStep.responseEffect, B.responseMatrix_unitary]
      rw [hp, hTrue]
      simp [bornWeight]
    · have hp : pass (label r) = fun z => decide (read z = expect r) := by
        funext z
        change (if keep r then _ else true) = _
        simp [he, expect]
      simp only [hp, if_true]
  simp only [hEq] at hFull
  exact sourceMeasuredProjection_missing_restricted_le S κ L first B prep q msg read T V (sourceSignedDilation_isometry B j)
    expect keep rigidity δ hRigid hFull

end QSampVerif.HNTest
