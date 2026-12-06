import Theorems.Lem_QSampVerif_NativeSourceCanonicalActualDensity
import Theorems.Lem_QSampVerif_ProtocolNativePristineLowComparison

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript
open NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The original signed source amplitude admits an arbitrary branchwise
expression for its readout once that expression agrees on the actual
admitted path, checked log, and coherent source density. -/
theorem protocolNativePristineLowAmplitude_of_branchReadout {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (hK : p.modes.length = p.side*p.side)
    (reference : Question 9) (anchor : Fin N → Fin 9) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (read : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → ℂ)
    (branches : ∀ (T : Finset (Fin p.modes.length)), (↥T → SourceDefectFamily) →
      (Fin N → NativeSourceSetupWithoutTags p.bits) → NativeSourceCanonicalBranchReader (S := S) P p N ℂ)
    (agree : ∀ (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily) setup
        pick marks hFull modes hMarked path hKeep s a,
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < 256*(p.defect : ℝ) →
      let log := (path.log (p.side*p.side)).withCheckedTags p.side marks a
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity path hFull hKeep marks s a
      read log ρ = branches T f setup pick marks hFull modes hMarked path hKeep s a log ρ) :
    let B := Fin N → NativeSourceSetupWithoutTags p.bits
    let t := 256*(p.defect : ℝ)
    let w := (Fintype.card B : ℝ)⁻¹
    protocolNativePristineLowAmplitude P p N hK reference anchor cipher read =
      ∑ j ∈ Finset.range p.defect, ∑ T ∈ (Finset.univ : Finset (Fin p.modes.length)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) •
          (w • ∑ setup : B, nativeSourceCanonicalPristineLowReadout P p N hK setup cipher reference anchor t T f
            (branches T f setup)) := by
  intro B t w
  unfold protocolNativePristineLowAmplitude
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun f _ => ?_
  apply congrArg (_ • ·)
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun setup _ => ?_
  exact nativeSourceCanonicalPristineLowReadout_congr_density P p N hK setup cipher reference anchor t T f
    (fun _ _ _ _ _ _ _ _ _ => read) (branches T f setup) (agree T f setup)

end QSampVerif.HNTest.NativeMeasurement
