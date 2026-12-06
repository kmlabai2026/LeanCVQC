import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedReferenceInput

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

/-- On its own original roster, the common spectator chart is the
identity on the physical source coefficient. -/
theorem protocolNativeGraphSourceCommonCipher_self {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ r*r)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    protocolNativeGraphSourceCommonCipher plans rfl hFit H conjugate pauli count bound K =
      H * protocolNativeGraphSourceEntryCipher plans hFit conjugate pauli count bound K := by
  ext i j
  rfl

/-- The common-chart source arm is the literal recorded graph Fourier
diagonal on an original ranked roster. The actual source guard is
imposed before the Fourier coefficient and the clear state is the
source mode product at the same original retained sites. -/
theorem originalGraphSourceCommonSide_recorded {S : Type*} [Fintype S] {n r : ℕ} [NeZero r]
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap : ℕ)
    (p : List MBQCCopyPlan) (hFit : mbqcPlanVertices p ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Qubits (r*r-mbqcPlanVertices p) × S → ℂ)
    (K : OriginalGraphSourceLabels p hFit marks equatorial → Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ)
    (allow : OriginalGraphSourceLabels p hFit marks equatorial → Prop)
    (ν : OriginalGraphSourceLabels p hFit marks equatorial) :
    let Ref := Qubits (r*r-mbqcPlanVertices p) × S
    let setup := protocolPreparationFrontSetup source b lam C suffixCap p
    let E := mbqcOriginalRosterInputEquiv p Ref
    let ψ (u : Qubits (mbqcPlanVertices p)) := ∏ j : Fin (mbqcPlanVertices p),
      (computationSiteLabel ((setup.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let clear (z : MBQCOriginalRosterBasis p Ref 0) := ψ (E z).1 * η (E z).2
    let l a := if allow a then H * protocolNativeGraphSourceEntryCipher p hFit conjugate pauli count bound (K a) else 0
    let e := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hFit marks equatorial)
    let z := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceComp p hFit marks equatorial)
    originalGraphSourceCommonSide p rfl hFit marks equatorial H conjugate pauli count bound η
      (fun a => if allow a then K a else 0) ν =
      mbqcOriginalRosterSourceFourierSide e z l clear ν := by
  intro Ref setup E ψ clear l e z
  have hClear : clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η :=
    protocolPreparationFrontSetup_graphClear source b lam C suffixCap p η
  have hWord (a : OriginalGraphSourceLabels p hFit marks equatorial) :
      protocolNativeGraphSourceCommonCipher p rfl hFit H conjugate pauli count bound (if allow a then K a else 0) = l a := by
    by_cases h : allow a
    · simp only [if_pos h,l,protocolNativeGraphSourceCommonCipher_self]
    · simp only [if_neg h,l,protocolNativeGraphSourceCommonCipher_self,protocolNativeGraphSourceEntryCipher_zero,Matrix.mul_zero]
  unfold originalGraphSourceCommonSide
  rw [← hClear,funext hWord]

end

end QSampVerif.HNTest.NativeMeasurement
