import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTensorGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 13200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

/-- The two exact original Bell-responded source coefficients may have
separate amplitudes and frame words. Their recorded local vectors are
identical on all copies outside the actual marked source support. -/
theorem originalGraphSourceCommonSide_copyVector_agrees
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start r m : ℕ} [NeZero r]
    (p : List MBQCCopyPlan) (hp : m = mbqcPlanVertices p) (hFit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Qubits (r*r-m) × S → ℂ)
    (K L : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial →
      Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (ν ω : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial)
    (record : MBQCOriginalRankedGraphRecord P p (Qubits (r*r-m) × S) cap start)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns) (l b : ℕ → Bool) :
    let fit : mbqcPlanVertices p ≤ r*r := hp ▸ hFit
    let equator := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p fit marks equatorial)
    (∀ j < record.count, l j = true → j ∈ mbqcOriginalMarkedFrameClocks equator) →
    (∀ j < record.count, b j = true → j ∈ mbqcOriginalMarkedFrameClocks equator) →
    let u := originalGraphSourceCommonSide p hp hFit marks equatorial H conjugate pauli count bound η K ν
    let v := originalGraphSourceCommonSide p hp hFit marks equatorial H conjugate pauli count bound η L ω
    ∀ i ∉ mbqcTouchedCopies p marks, record.copyVector columns l u i = record.copyVector columns b v i := by
  intro fit equator hL hR u v i hi
  let E := originalGraphSourceEquator p fit marks equatorial
  let C := originalGraphSourceComp p fit marks equatorial
  let comp := mbqcOriginalGraphMarkedEmbedding p C
  have hE := mbqcOriginalGraphMarkedEmbedding_mem p fit marks E (Finset.filter_subset _ _)
  have hC := mbqcOriginalGraphMarkedEmbedding_mem p fit marks C (Finset.filter_subset _ _)
  let X (a : OriginalGraphSourceLabels p fit marks equatorial) :=
    protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound (K a)
  let Y (a : OriginalGraphSourceLabels p fit marks equatorial) :=
    protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound (L a)
  let ψ := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η
  have h := record.sourceCopyFactor_agrees_of_supportedFrames columns l b fit marks marks equator comp equator comp
    hE hC hE hC hL hR X Y ν ω ψ ψ i (fun h => hi ((Finset.mem_union.mp h).elim id id))
  exact congrArg (WithLp.toLp 2) h

end

end QSampVerif.HNTest.NativeMeasurement
