import Theorems.Lem_QSampVerif_ProtocolNativePristineLowComparison
import Theorems.Lem_QSampVerif_ProtocolNativeSourceSetupAverage

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolRosterPlansFromTape protocolScale protocolPreparationGeometry

/-- Width of the original verifier's private source tape. -/
noncomputable def protocolNativeSourceCoinWidth (S : QFHEScheme) (b lam : ℕ) (C : TargetCircuit) : ℕ :=
  let μ := protocolScale lam C.encode.length
  protocolPreparationPublicAttempts lam C * rspAttemptCoinWidth S (μ^b) protocolSourceDepth (protocolCoinPrecision μ)

/-- The literal verifier tape decomposes into the initial source coins
and all of the remaining original coins. -/
theorem protocolNativeSourceCoinWidth_le {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) :
    protocolNativeSourceCoinWidth S b lam C ≤ V.coinLen (commonInput lam C) := by
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hCount : protocolPreparationPublicAttempts lam C = rspAttemptCount p.calibration p.modes.length p.defect :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hSource : protocolNativeSourceCoinWidth S b lam C ≤ (offset x).length := by
    unfold protocolNativeSourceCoinWidth
    rw [hCount]
    exact hFront.sourceCoins_le_preparationOffset lam C []
  have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C []).2.2.2.2.1
  have hLength : (offset x).length = rspFrontPreparationOffset S p plans :=
    (congrArg List.length hOffset).trans List.length_replicate
  have hCoins : V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum := by
    rw [hCoin]
    exact (hFront lam C []).2.2.2.2.2.2.2.1
  exact hSource.trans (hLength.trans_le ((Nat.le_add_right _ _).trans_eq hCoins.symm))

/-- One fixed original post-source tape contributes the exact canonical
small-minority signed value with the chosen terminal weights. -/
noncomputable def protocolNativePristineSourceTailValue (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) : ℝ :=
  let x := commonInput lam C
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  protocolNativePristineLowValue (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s)) weight later)

/-- Each original continuation tape reads all terminal weights from the
same finite signed source output. -/
theorem protocolNativePristineSourceTailValue_weighted (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let value := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later
    value weight = ∑ o, weight o * value (fun i => if i = o then 1 else 0) := by
  intro value
  let x := commonInput lam C
  let tape := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h : p.Valid := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  exact protocolNativePristineLowValue_weighted (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    V x later (fun s => nativeOutputWord width (some s)) weight

/-- Average the canonical singleton output on the actual verifier tail.
This finite signed output is fixed before the terminal distinguisher. -/
noncomputable def protocolNativePristineSourceReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) : Qubits width → ℂ :=
  let tailWidth := V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C
  fun o => (((2 : ℝ)^tailWidth)⁻¹ * ∑ extra : Qubits tailWidth,
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra) (fun i => if i = o then 1 else 0) : ℝ)

/-- A terminal test of the common output is the average of its weighted
canonical values on the same original continuation tapes. -/
theorem acceptedExpectation_protocolNativePristineSourceReadout (S : QFHEScheme) (b : ℕ)
    (V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (D : QDistinguisher) :
    let tailWidth := V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C
    let Y := protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) =
      ((2 : ℝ)^tailWidth)⁻¹ * ∑ extra : Qubits tailWidth,
        protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra)
          (fun o => D.accept (some (nativeOutputBits width o))) := by
  intro tailWidth Y
  rw [acceptedExpectation_nativeOutput]
  let probability := ((2 : ℝ)^tailWidth)⁻¹
  let weight (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let value (extra : Qubits tailWidth) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width (List.ofFn extra)
  let rows (extra : Qubits tailWidth) (o : Qubits width) := value extra (fun i => if i = o then 1 else 0)
  have hWeighted (extra : Qubits tailWidth) : value extra weight = ∑ o, weight o * rows extra o :=
    protocolNativePristineSourceTailValue_weighted S b V suffix offset family lam C P reference width (List.ofFn extra) weight
  have hY (o : Qubits width) : (Y o).re = probability * ∑ extra, rows extra o := Complex.ofReal_re _
  change (∑ o, weight o*(Y o).re) = probability * ∑ extra, value extra weight
  rw [show (∑ o, weight o*(Y o).re) = probability * ∑ o, ∑ extra, weight o*rows extra o by
    simp only [hY,Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun extra _ => mul_left_comm ..]
  rw [Finset.sum_comm]
  exact congrArg (probability * ·) (Finset.sum_congr rfl fun extra _ => (hWeighted extra).symm)

end QSampVerif.HNTest.NativeMeasurement
