import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFrameMean

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection NativeLabel
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

/-- The charge assigned to a single original frame mean uses the
incoming Bell-cut reference at each public record. Its complete
edge, Pauli and terminal reference is the same charge. -/
theorem originalGraphRecordedFrameMean_reference {U B I A T S : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan} {cap start : ℕ}
    (record : A → T → MBQCOriginalRankedGraphRecord P p S cap start)
    (columns : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : U → B → I → MBQCOriginalRosterCoherentSide P.n p S 0)
    (η : U → S → ℂ) (scale : ℝ) (pass : B → Prop) :
    let mass (w : U) (a : B) (i : I) := refMass (liveReference (Live p) (amplitudeDensity (η w))) (u w a i).cipher
    let terminal (w : U) (a : B) (i : I) (θ : A) (τ : T) :=
      let r := record θ τ
      ∑ edge : Path P start r.count, ∑ q : FutureUseMasks r.width 0 r.count,
        ∑ terminal : r.Tail, (r.onPath edge q terminal).referenceMass columns (u w a i) (amplitudeDensity (η w))
    graphRecordedFrameMean scale pass (fun w a i (_ : A) (_ : T) => mass w a i) =
      graphRecordedFrameMean scale pass terminal := by
  intro mass terminal
  congr 1
  funext w a i θ τ
  exact ((record θ τ).referenceMass_complete_paths columns (u w a i) (amplitudeDensity (η w))).symm

/-- The complete incoming reference in a guarded original physical
frame mean is nonnegative at every admitted source cell. -/
theorem originalGraphRecordedFrameMean_mass_nonneg {U B I A T S : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype T] [Fintype S] [DecidableEq S]
    {P : Prover} {p : List MBQCCopyPlan}
    (u : U → B → I → MBQCOriginalRosterCoherentSide P.n p S 0)
    (η : U → S → ℂ) (scale : ℝ) (hScale : 0 ≤ scale) (pass : B → Prop) :
    0 ≤ graphRecordedFrameMean scale pass fun w a i (_ : A) (_ : T) =>
      refMass (liveReference (Live p) (amplitudeDensity (η w))) (u w a i).cipher := by
  have hMass (w : U) (a : B) (i : I) :
      0 ≤ refMass (liveReference (Live p) (amplitudeDensity (η w))) (u w a i).cipher := by
    have hPos := liveReference_pos (L := Live p) _ (Matrix.posSemidef_vecMulVec_self_star (η w))
    exact (RCLike.nonneg_iff.mp ((hPos.mul_mul_conjTranspose_same (u w a i).cipher).trace_nonneg)).1
  unfold graphRecordedFrameMean
  apply smul_nonneg hScale
  apply smul_nonneg (by positivity)
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun a _ => ?_
  split
  · refine Finset.sum_nonneg fun i _ => smul_nonneg (by positivity) (Finset.sum_nonneg fun θ _ => ?_)
    exact smul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ => hMass w a i)
  · exact le_rfl

end

end QSampVerif.HNTest.NativeMeasurement
