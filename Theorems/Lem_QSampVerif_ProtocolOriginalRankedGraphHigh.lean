import Theorems.Lem_QSampVerif_ProtocolOriginalRankedCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

private theorem refMass_amplitude_nonnegative {L S O : Type*} [Fintype L] [DecidableEq L] [Fintype S] [Fintype O]
    (η : S → ℂ) (G : Matrix O (L × S) ℂ) : 0 ≤ refMass (liveReference L (amplitudeDensity η)) G := by
  have hΩ : (amplitudeDensity η).PosSemidef := Matrix.posSemidef_vecMulVec_self_star η
  exact (RCLike.nonneg_iff.mp ((liveReference_pos _ hΩ).mul_mul_conjTranspose_same G).trace_nonneg).1

private theorem rankColorWeighted_le {A B : Type*} [Fintype A] [Fintype B] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (f g : A → B → ℝ) (h : ∀ i j, f i j ≤ g i j) :
    a * (∑ i, b * ∑ j, f i j) ≤ a * (∑ i, b * ∑ j, g i j) :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h i j) hb) ha

/-- At a fixed original public raw/Pauli/angle/terminal record, the
ranked selected-resource trace on any one marked mode profile has
the original trap bound against one common normalized ciphertext
reference. Profiles are restricted inside the original uniform
rank and color sum. -/
theorem originalRankedPreparationGraphTrace_le {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : Prover) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)],
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support := originalRankedPreparationDetectedSupport base address marks record.pauli
    let weight (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then (record.transport (geom r c)).selectedTrace (columns r c) (w r c) (selected r c) aux else 0
    let reference := record.referenceMass (columns baseRank baseColors) u (amplitudeDensity (aux *ᵥ η))
    (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight r c) ≤ reference * (3/4 : ℝ)^support.card := by
  intro m plans base address geom record u w selected columns active _ hCipher hCharacter hClear hCharge support weight reference
  let actual r c := record.transport (geom r c)
  have hRef : 0 ≤ reference := refMass_amplitude_nonnegative (aux *ᵥ η) (record.matrix
    (columns baseRank baseColors) (record.fixed u))
  let mass r c := reference * (actual r c).clearMass (w r c)
  have hWeight (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) : weight r c ≤ mass r c := by
    by_cases hActive : active r c
    · have hGeometry := record.referenceMass_geometry (geom r c) (columns baseRank baseColors) (columns r c)
        u (w r c) (hCipher r c hActive) (hCharacter r c hActive) (amplitudeDensity (aux *ᵥ η))
      have hTrace := (actual r c).selectedTrace_eq (columns r c) (w r c) (selected r c) aux η hη (hClear r c)
      change weight r c ≤ reference * (actual r c).clearMass (w r c)
      rw [show weight r c = (actual r c).selectedTrace (columns r c) (w r c) (selected r c) aux from if_pos hActive,
        hTrace,← hGeometry,mul_comm]
    · have hMass : 0 ≤ (actual r c).clearMass (w r c) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [show weight r c = 0 from if_neg hActive]
      exact mul_nonneg hRef hMass
  refine (rankColorWeighted_le (by positivity) (by positivity) weight mass hWeight).trans ?_
  exact originalRankedPreparationCoherentTrapBank_le kind v ell bits π before after order baseRank baseColors marks cap
    (fun j => nativePacketProverStep P (start+j)) record.raw η hη reference hRef record.pauli w
    (fun r c => (actual r c).angle) (fun r c => (actual r c).frames) hClear hCharge

end

end QSampVerif.HNTest.NativeMeasurement
