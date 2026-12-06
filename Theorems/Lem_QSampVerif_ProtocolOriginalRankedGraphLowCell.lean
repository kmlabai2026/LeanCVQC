import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPairCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedTensorGeometry

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows

/-- At one literal low graph row, the original signed mean is bounded
by the four-phase positive forest continuation on the same admitted
records and the original incoming terminal references. -/
theorem originalRankedGraphLowCell_centered {A O S R : Type*}
    [Fintype A] [Fintype O] [Fintype S] [DecidableEq S] [Fintype R]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (master : MBQCOriginalRankedGraphRecord P p S cap start) (f : master.LiteralPhysicalPath)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (plans : R → List MBQCCopyPlan) (cell : ∀ x, OriginalRankedGraphPairCell master A O (plans x))
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (leftFrame rightFrame : ℕ → Bool)
    (η : S → ℂ) (aux : Matrix S S ℂ) (marksL marksR : Finset (Fin p.length))
    (d : ℕ) (hL : marksL.card ≤ d) (hR : marksR.card ≤ d) (target : O → ℂ) (err : ℝ) (hErr : 0 ≤ err)
    (hCipherL : ∀ x, u.cipher = (cell x).left.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry S 0))
    (hCipherR : ∀ x, v.cipher = (cell x).right.cipher.submatrix id (mbqcOriginalRosterGeometryBasis (cell x).geometry S 0))
    (hChargeL : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 u.charge = (cell x).left.charge)
    (hChargeR : ∀ x, mbqcOriginalRosterGeometryCharacters (cell x).geometry 0 v.charge = (cell x).right.charge)
    (hClearL : ∀ x, (cell x).left.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η)
    (hClearR : ∀ x, (cell x).right.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans x)) η) :
    let r := master.onPath f.1 f.2.1 f.2.2
    let record (x : R) := r.transport (cell x).geometry
    let copies (x : R) := mbqcOriginalRosterGeometryCopies (cell x).geometry
    let cipher (x : R) := (Equiv.arrowCongr (mbqcOriginalRosterGeometryRows (cell x).geometry) (Equiv.refl Bool)).symm
    let a (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns leftFrame (cell x).left (copies x i)
    let b (x : R) (i : Fin p.length) := (record x).copyVector (cell x).columns rightFrame (cell x).right (copies x i)
    (∀ x i, i ∉ marksL ∪ marksR → a x i = b x i) →
    let keep (x : R) := (record x).pairedClearPass (cell x).columns (cell x).left (cell x).right leftFrame rightFrame η
    let read (x : R) := (record x).recordedTensorRead (copies x) (cell x).selected (cipher x) (keep x) ((cell x).guardedObserver f)
    (∀ phase : (marksL ∪ marksR : Finset (Fin p.length)) → Fin 4, ∀ N : Matrix (Qubits P.n) (Rows p → Bool) ℂ,
      let z (x : R) := copywisePolarizedVector (marksL ∪ marksR) (a x) (b x) phase
      acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, read x (copywiseOuterProduct (z x) (z x))
        (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤ 2*err*graphEffectiveCipherMass N) →
    let Ω := amplitudeDensity (aux *ᵥ η)
    let ml := ({r with frame := leftFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns u Ω
    let mr := ({r with frame := rightFrame} : MBQCOriginalRankedGraphRecord P p S cap start).referenceMass columns v Ω
    acceptedL1 (centerAccepted target ((Fintype.card R : ℂ)⁻¹ • ∑ x : R, (cell x).output leftFrame rightFrame aux f)) ≤
      4*16^d*err*Real.sqrt (ml*mr) := by
  intro r record copies cipher a b hAgree keep read hPositive Ω ml mr
  let w := (Fintype.card R : ℝ)⁻¹
  have hScalar : (w : ℂ) = (Fintype.card R : ℂ)⁻¹ := by simp only [w,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hPos (phase : (marksL ∪ marksR : Finset (Fin p.length)) → Fin 4)
      (N : Matrix (Qubits P.n) (Rows p → Bool) ℂ) := hPositive phase N
  have h := r.transportedRankedSelectedPairedOutput_cross_le plans (fun x => (cell x).geometry) columns
    (fun x => (cell x).columns) u v (fun x => (cell x).left) (fun x => (cell x).right)
    hCipherL hCipherR hChargeL hChargeR leftFrame rightFrame η aux hClearL hClearR
    (fun x => (cell x).selected) (fun x => (cell x).guardedObserver f) marksL marksR d hL hR (fun _ => w) target err hErr hAgree
  have hBound := h (by
    intro phase N
    simp only [hScalar,← Finset.smul_sum]
    exact hPos phase N)
  simpa only [hScalar,← Finset.smul_sum,OriginalRankedGraphPairCell.output,MBQCOriginalRankedGraphRecord.frames,
    MBQCOriginalRankedGraphRecord.count,ml,mr,MBQCOriginalRankedGraphRecord.referenceMass,
    MBQCOriginalRankedGraphRecord.matrix,MBQCOriginalRankedGraphRecord.response,Ω,amplitudeDensity,r] using hBound

end

end QSampVerif.HNTest.NativeMeasurement
