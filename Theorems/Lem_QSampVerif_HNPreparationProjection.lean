import Theorems.Lem_QSampVerif_HNCanonicalParity

set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The decoded preparation readout prescribes the parity of any selected
coordinates of the literal nine-bit outcome. -/
def preparationReportedParity (a : Qubits 9) (lab : Str) : Bool :=
  dotBits (fun i => lab.getD i.val false) a

private theorem preparationParity_of_accepted {w : ℕ} (axes : Fin 9 → Axis) (a : Qubits 9)
    (lab raw : Str) (hOut : 9 ≤ w)
    (h : (wrapConsistency (mixedBasis X axes) true true).acceptsReport lab raw = true) :
    parityReport ((reportMask (w := w) a).map Fin.val) raw = preparationReportedParity a lab := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : raw.take 9 = lab.take 9 := (beq_iff_eq.mp h.2).symm
  have hc (i : Fin 9) : raw.getD i.val false = lab.getD i.val false :=
    (reportPrefix_getD raw i.val 9 i.isLt).symm.trans
      ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD lab i.val 9 i.isLt))
  rw [reportMask_parity_eq_dot a raw hOut, preparationReportedParity, funext hc]

/-- The final mixed-basis item's matching marginal certifies the prescribed
parities of the actual encrypted preparation answer. -/
theorem preparationParity_marginal_loss {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := preparationQuestion 9 axes
    let ψ := runLayered prep (zeroState n)
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
    let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight ((1 - B.responseEffect q.code (fun z => decide (read z = label r))) *ᵥ φ r)) ≤
      sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency (mixedBasis X axes) true true
  let q := preparationQuestion 9 axes
  let ψ := runLayered prep (zeroState n)
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  have hLoss : bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ sourceLocalLoss bits ε η := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun i => i.elim0)
    let c : SourceTestCoins := { seed with
      item := 5, pureAxis := X, mixed := axes,
      consistent := true, secondMarginal := true }
    exact ⟨c, by change (5 : Fin 6) ≠ 4; decide, rfl⟩
  have hMiss := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
    (fun lab raw => decide (read raw = preparationReportedParity a lab))
    (fun lab raw h => decide_eq_true (preparationParity_of_accepted axes a lab raw hOut h))
  have hLen : (C.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q (Nat.zero_le _)
  dsimp only [fixedFirstState] at hMiss
  rw [hLen] at hMiss
  exact hMiss.trans hLoss

/-- Every prescribed preparation parity has small projection defect on its
original encrypted branch, in the canonical extracted axes. -/
theorem preparationParity_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (axes : Fin 9 → Axis) (a : Qubits 9) :
    let ℓ := Question.frameWidth 9
    let q := preparationQuestion 9 axes
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    let T := canonicalMixedParity (A := Qubits n) axes a
    let V := sourceSignedDilation B j
    let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤
      mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η + 2 * sourceLocalLoss bits ε η := by
  let ℓ := Question.frameWidth 9
  let q := preparationQuestion 9 axes
  let T := canonicalMixedParity (A := Qubits n) axes a
  let V := sourceSignedDilation B j
  let label (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    preparationReportedParity a (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let loss := mixedRigidityLoss bits ε η + 1022 * globalSignLoss bits ε η
  let δ := sourceLocalLoss bits ε η
  have hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign q.code read - T *ₘ V) ≤ 2 * loss :=
    (sourceCanonicalParities_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q (Nat.zero_le _) j).2 axes a
  have hDisagree := preparationParity_marginal_loss S κ L bits first B prep decode ε η hChsh hScore hOut axes a
  have h := sourceMeasuredProjection_missing_le S κ L first B prep q q.code read T V (sourceSignedDilation_isometry B j)
    label (2 * loss) δ hRigid hDisagree
  exact h.trans (le_of_eq (by change 2 * loss / 2 + 2 * δ = loss + 2 * δ; ring))

end QSampVerif.HNTest
