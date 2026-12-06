import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHigh
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphReference

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 13400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i

private theorem highTrace_sum_le {I J : Type*} [Fintype I] [Fintype J]
    (threshold : ℕ) (support : I → ℕ) (a : I → J → ℝ) (q : I → J → ℝ)
    (hQ : ∀ i j, 0 ≤ q i j) (hBound : ∀ i j, a i j ≤ q i j * (3/4 : ℝ)^support i) :
    (∑ i, ∑ j, if threshold ≤ support i then a i j else 0) ≤ (3/4 : ℝ)^threshold * ∑ i, ∑ j, q i j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : threshold ≤ support i
  · rw [if_pos h,mul_comm]
    exact (hBound i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (hQ i j))
  · rw [if_neg h]
    exact mul_nonneg (pow_nonneg (by norm_num) _) (hQ i j)

/-- Above a detectable-support threshold, the physical original graph
trace in one ranked job is bounded by the exponential trap factor
times its input reference. The sum retains every original raw graph
reply, measured Pauli refinement and terminal prover reply. -/
theorem originalRankedPreparationGraphHighTrace_le {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    {K : ℕ} (P : Prover) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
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
    let support (f : record.Hist) := originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli
    let weight (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then ((record.onHistory f t).transport (geom r c)).selectedTrace
        (columns r c) (w r c) (selected r c) aux else 0
    (∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
      (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight f t r c) else 0) ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ hCipher hCharacter hClear hCharge support weight
  let Ω := amplitudeDensity (aux *ᵥ η)
  let inputRef (f : record.Hist) (t : record.Tail) := (record.onHistory f t).referenceMass
    (columns baseRank baseColors) u Ω
  let val (f : record.Hist) (t : record.Tail) :=
    (m.factorial : ℝ)⁻¹ * (∑ r, ((2 : ℝ)^m)⁻¹ * ∑ c, weight f t r c)
  have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star (aux *ᵥ η)
  have hVal (f : record.Hist) (t : record.Tail) : val f t ≤ inputRef f t * (3/4 : ℝ)^(support f).card :=
    originalRankedPreparationGraphTrace_le P cap start kind v ell bits π before after order baseRank baseColors marks
      η hη aux (record.onHistory f t) u w selected columns active hCipher hCharacter hClear hCharge
  have hRef (f : record.Hist) (t : record.Tail) : 0 ≤ inputRef f t := by
    let a := record.onHistory f t
    let G := a.matrix (columns baseRank baseColors) (a.fixed u)
    exact (RCLike.nonneg_iff.mp ((liveReference_pos _ hΩ).mul_mul_conjTranspose_same G).trace_nonneg).1
  have hComplete : (∑ f : record.Hist, ∑ t : record.Tail, inputRef f t) =
      refMass (liveReference (Live base) Ω) u.cipher :=
    record.referenceMass_complete (columns baseRank baseColors) u Ω
  exact (highTrace_sum_le threshold (fun f => (support f).card) val inputRef hRef hVal).trans_eq
    (congrArg ((3/4 : ℝ)^threshold * ·) hComplete)

end

end QSampVerif.HNTest.NativeMeasurement
