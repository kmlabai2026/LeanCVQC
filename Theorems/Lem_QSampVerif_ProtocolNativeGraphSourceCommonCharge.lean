import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonSpectator
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedChargeGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

/-- The original marked source vertices split by the fixed source
mode profile. Both groups keep their original chronological order. -/
def originalGraphSourceEquator (p : List MBQCCopyPlan) {K : ℕ} (hFit : mbqcPlanVertices p ≤ K)
    (marks : Finset (Fin K)) (equatorial : Fin K → Prop) :
    Finset (Fin (mbqcPlanVertices p)) :=
  (mbqcOriginalActiveMarkedSlots p hFit marks).filter (fun a => equatorial (a.castLE hFit))

def originalGraphSourceComp (p : List MBQCCopyPlan) {K : ℕ} (hFit : mbqcPlanVertices p ≤ K)
    (marks : Finset (Fin K)) (equatorial : Fin K → Prop) :
    Finset (Fin (mbqcPlanVertices p)) :=
  (mbqcOriginalActiveMarkedSlots p hFit marks).filter (fun a => ¬ equatorial (a.castLE hFit))

abbrev OriginalGraphSourceLabels (p : List MBQCCopyPlan) {K : ℕ} (hFit : mbqcPlanVertices p ≤ K)
    (marks : Finset (Fin K)) (equatorial : Fin K → Prop) :=
  (Fin (originalGraphSourceEquator p hFit marks equatorial).card → ZMod 8) ×
    (Fin (originalGraphSourceComp p hFit marks equatorial).card → ZMod 2)

/-- Read the marked Fourier descriptions from the original
chronological graph seed word. -/
def originalGraphSourceWord (p : List MBQCCopyPlan) {K : ℕ} (hFit : mbqcPlanVertices p ≤ K)
    (marks : Finset (Fin K)) (equatorial : Fin K → Prop)
    (key : Fin (mbqcPlanVertices p) → MBQCPadWord.Key) :
    OriginalGraphSourceLabels p hFit marks equatorial :=
  mbqcOriginalRosterSourceDescriptions
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hFit marks equatorial))
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceComp p hFit marks equatorial))
    ((mbqcOriginalRosterInputKeysEquiv p).symm key)

/-- The physical source arm at one original frequency uses the
Bell-responded coefficient and the current ranked roster's clear product. -/
def originalGraphSourceCommonSide {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    (p : List MBQCCopyPlan) (hp : m = mbqcPlanVertices p) (hFit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Qubits (r*r-m) × S → ℂ)
    (K : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial →
      Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial →
      MBQCOriginalRosterCoherentSide n p (Qubits (r*r-m) × S) 0 :=
  mbqcOriginalRosterSourceFourierSide
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p (hp ▸ hFit) marks equatorial))
    (mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceComp p (hp ▸ hFit) marks equatorial))
    (fun a => protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound (K a))
    (mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)

theorem originalGraphSourceCommonSide_charge_zero {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    (p : List MBQCCopyPlan) (hp : m = mbqcPlanVertices p) (hFit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Qubits (r*r-m) × S → ℂ)
    (K : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial →
      Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ)
    (ν : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial)
    (i : Fin p.length) (hi : i ∉ mbqcTouchedCopies p marks) :
    ((originalGraphSourceCommonSide p hp hFit marks equatorial H conjugate pauli count bound η K ν).charge i) = 0 := by
  exact mbqcOriginalGraphMarkedTypes_charge_zero p (hp ▸ hFit) marks equatorial ν i
    (fun hi' => hi ((mbqcTouchedCopies_iff_public p marks i).mpr hi'))

/-- Agreement of original long-key source coefficients yields the
same Fourier frequency, ciphertext rectangle, and physical charges
at every rank/color realization of the fixed marked mode profile. -/
theorem originalGraphSourceCommonSide_geometry {S : Type*} [Fintype S] {n r m : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : m = mbqcPlanVertices p) (hq : m = mbqcPlanVertices q) (hFit : m ≤ r*r)
    (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits n) (Qubits n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Qubits (r*r-m) × S → ℂ)
    (K : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial →
      Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ)
    (L : OriginalGraphSourceLabels q (hq ▸ hFit) marks equatorial →
      Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ) :
    let ep := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p (hp ▸ hFit) marks equatorial)
    let zp := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceComp p (hp ▸ hFit) marks equatorial)
    let eq := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q (hq ▸ hFit) marks equatorial)
    let zq := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceComp q (hq ▸ hFit) marks equatorial)
    let F := finCongr (congrArg mbqcVertexCount h)
    let keyP := originalGraphSourceWord p (hp ▸ hFit) marks equatorial
    let keyQ (key : Fin (mbqcPlanVertices p) → MBQCPadWord.Key) :=
      originalGraphSourceWord q (hq ▸ hFit) marks equatorial (key ∘ F.symm)
    ∃ M : OriginalGraphSourceLabels p (hp ▸ hFit) marks equatorial ≃ OriginalGraphSourceLabels q (hq ▸ hFit) marks equatorial,
      (∀ key, keyQ key = M (keyP key)) ∧
      ((∀ a, K (keyP a) = L (keyQ a)) → ∀ ν,
        let u := originalGraphSourceCommonSide p hp hFit marks equatorial H conjugate pauli count bound η K ν
        let w := originalGraphSourceCommonSide q hq hFit marks equatorial H conjugate pauli count bound η L (M ν)
        u.cipher = w.cipher.submatrix id (mbqcOriginalRosterGeometryBasis h (Qubits (r*r-m) × S) 0) ∧
        mbqcOriginalRosterGeometryCharacters h 0 u.charge = w.charge) := by
  intro ep zp eq zq F keyP keyQ
  obtain ⟨I,J,_,_,hEq,hZ,_⟩ := mbqcOriginalGraphMarkedCharge_geometry h (hp ▸ hFit) (hq ▸ hFit) marks
    equatorial equatorial (fun _ _ => Iff.rfl)
  let char := mbqcOriginalMarkedLabelEquiv I J
  refine ⟨char,mbqcOriginalRosterSourceDescriptions_geometry h I J ep zp eq zq hEq hZ,?_⟩
  intro hKey
  let G := fun a => protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound (K a)
  let T := fun a => protocolNativeGraphSourceCommonCipher q hq hFit H conjugate pauli count bound (L a)
  let B := mbqcOriginalRosterGeometryBasis h (Qubits (r*r-m) × S) 0
  have hLong (a : Fin (mbqcPlanVertices p) → MBQCPadWord.Key) : G (keyP a) = (T (keyQ a)).submatrix id B := by
    change protocolNativeGraphSourceCommonCipher p hp hFit H conjugate pauli count bound (K (keyP a)) =
      (protocolNativeGraphSourceCommonCipher q hq hFit H conjugate pauli count bound (L (keyQ a))).submatrix id B
    rw [← hKey a]
    exact (protocolNativeGraphSourceCommonCipher_geometry h hp hq hFit H conjugate pauli count bound (K (keyP a))).symm
  have hCoeff := mbqcOriginalRosterSourceCoefficient_geometry h I J ep zp eq zq G T hEq hZ hLong
  exact mbqcOriginalRosterSourceFourierSide_geometry h I J ep zp eq zq G T
    (mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput q) η) hEq hZ hCoeff

end

end QSampVerif.HNTest.NativeMeasurement
