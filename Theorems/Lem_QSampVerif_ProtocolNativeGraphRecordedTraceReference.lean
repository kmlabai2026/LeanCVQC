import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearHistory

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 13700

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest HNTest.NativeMeasurement HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix ComplexOrder

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The original clear replay loses only mass rejected by its private
tests, with any fixed complete measured Pauli word and Fourier frame. -/
theorem clearMass_le_bornWeight (record : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) : record.clearMass u ≤ bornWeight u.clear := by
  unfold clearMass out
  apply mbqcOriginalRosterCoherentSidePath_clear_mass_le p cap (fun i => p[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) record.raw record.angle 0 record.count
  simp only [count,Nat.zero_add,le_refl]

/-- The literal positive end-of-graph continuation is bounded by the
incoming ciphertext reference on its actual recorded row. The clear
tests and future verifier suffix can each only lower this weight. -/
theorem selectedPositiveOutput_reference_le {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    (record : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (η : S → ℂ) (hη : bornWeight η = 1)
    (hClear : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe) :
    acceptedL1 (record.selectedPositiveOutput hCols u selected aux observe) ≤
      record.referenceMass hCols u (amplitudeDensity (aux *ᵥ η)) := by
  have hClearMass : record.clearMass u ≤ 1 := by
    refine (record.clearMass_le_bornWeight u).trans_eq ?_
    rw [hClear,mbqcOriginalGraphModeInput_rosterWeight,hη]
  have hReference : 0 ≤ record.referenceMass hCols u (amplitudeDensity (aux *ᵥ η)) := by
    unfold referenceMass
    have hPos := liveReference_pos (L := Rows p → Bool) _ (Matrix.posSemidef_vecMulVec_self_star (aux *ᵥ η))
    exact (RCLike.nonneg_iff.mp ((hPos.mul_mul_conjTranspose_same _).trace_nonneg)).1
  refine (record.selectedPositiveOutput_le hCols u selected aux observe hObserve).trans ?_
  rw [record.selectedTrace_eq hCols u selected aux η hη hClear]
  exact mul_le_of_le_one_left hReference hClearMass

/-- The sum of the positive terminal references over the original
edge path, complete Pauli and terminal responses is exactly the input
reference on this fixed public angle, correction and frame tape. -/
theorem referenceMass_complete_paths (record : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (Ω : Matrix S S ℂ) :
    (∑ edge : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count,
      ∑ terminal : record.Tail, (record.onPath edge q terminal).referenceMass hCols u Ω) =
      refMass (liveReference (Live p) Ω) u.cipher := by
  have hPath := record.onHistory_sum_paths (fun r : MBQCOriginalRankedGraphRecord P p S cap start =>
    r.referenceMass hCols u Ω)
  exact hPath.symm.trans (record.referenceMass_complete hCols u Ω)

/-- The same positive recorded observer and original raw path used in
the paired Fourier expansion pay at most one incoming positive
ciphertext reference at a fixed frame, angles and terminal corrections. -/
theorem selectedPositiveOutput_paths_reference_le {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    {front prior V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    (record : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (η : S → ℂ) (hη : bornWeight η = 1)
    (hClear : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (observe : Path P start record.count → record.Tail → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ∀ a t, ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe a t)) :
    (∑ edge : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count, ∑ terminal : record.Tail,
      acceptedL1 ((record.onPath edge q terminal).selectedPositiveOutput hCols u selected aux (observe edge terminal))) ≤
      refMass (liveReference (Live p) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  rw [← record.referenceMass_complete_paths hCols u (amplitudeDensity (aux *ᵥ η))]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun t _ =>
    (record.onPath a q t).selectedPositiveOutput_reference_le hCols u selected aux η hη hClear (observe a t) (hObserve a t)

end

end QSampVerif.MBQCOriginalRankedGraphRecord
