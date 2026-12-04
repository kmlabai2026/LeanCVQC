import Theorems.Lem_QSampVerif_RSPTagLiteralAverage
import Theorems.Lem_QSampVerif_RSPTagEdgeCount

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

noncomputable section

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

/-- One fixed complete public history. The test can run the entire original
source and continuation with this history's raw responses fixed. It can act on
untested ideal ports and all other work registers through the reference. -/
structure RSPTagPhysicalHistory (R : Type*) [Fintype R] where
  orientation : RSPTagVertex r → Bool
  report : Str
  log : (Fin (Fintype.card (RSPCheckedTagEdge r S)) → RSPTagPairLabel) → RSPAttemptLog
  labels_at : ∀ a i, let e := ((rspCheckedTagEdgeOrder r S) i).val
    rspTagPrivateLabel r (log a) (rspTagPort r (e, false)) = (a i).1 ∧
    rspTagPrivateLabel r (log a) (rspTagPort r (e, true)) = (a i).2
  reference : Matrix R R ℂ
  reference_nonneg : 0 ≤ reference
  test : Matrix (TagPairs (Fintype.card (RSPCheckedTagEdge r S)) × R)
    (TagPairs (Fintype.card (RSPCheckedTagEdge r S)) × R) ℂ →ₗ[ℝ] ℝ
  test_monotone : Monotone test

namespace RSPTagPhysicalHistory

variable {r S} {R : Type*} [Fintype R]

private abbrev pairCount (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fintype.card (RSPCheckedTagEdge r S)

private abbrev edge (i : Fin (pairCount r S)) := ((rspCheckedTagEdgeOrder r S) i).val
private abbrev left (h : RSPTagPhysicalHistory r S R) (i : Fin (pairCount r S)) :=
  h.orientation (edge i).1
private abbrev right (h : RSPTagPhysicalHistory r S R) (i : Fin (pairCount r S)) :=
  h.orientation (rspTagForward r (edge i).2 (edge i).1)
private abbrev bitX (h : RSPTagPhysicalHistory r S R) (i : Fin (pairCount r S)) :=
  h.report.getD (rspTagEdgeReportIndex r (edge i)) false
private abbrev bitZ (h : RSPTagPhysicalHistory r S R) (i : Fin (pairCount r S)) :=
  h.report.getD (rspTagEdgeReportIndex r (edge i)+1) false

/-- The unnormalized input tensor for the independent ideal tag labels on the
checked original incidences. Each pair includes its uniform probability. -/
noncomputable def input (h : RSPTagPhysicalHistory r S R)
    (a : Fin (pairCount r S) → RSPTagPairLabel) :
    Matrix (TagPairs (pairCount r S)) (TagPairs (pairCount r S)) ℂ :=
  tagTensor _ fun i => rspTagPairInput (left h i) (right h i) (a i)

private theorem mass_nonneg (h : RSPTagPhysicalHistory r S R)
    (a : Fin (pairCount r S) → RSPTagPairLabel) : 0 ≤ h.test (h.input a ⊗ₖ h.reference) := by
  have hInput : 0 ≤ h.input a := tagTensor_nonneg _ _ fun i =>
    rspTagPairInput_nonneg (left h i) (right h i) (a i)
  have hK := (Matrix.nonneg_iff_posSemidef.mp hInput).kronecker
    (Matrix.nonneg_iff_posSemidef.mp h.reference_nonneg)
  calc
    0 = h.test 0 := (map_zero h.test).symm
    _ ≤ h.test (h.input a ⊗ₖ h.reference) := h.test_monotone hK.nonneg

noncomputable def accepted (h : RSPTagPhysicalHistory r S R) : ℝ :=
  ∑ a, if rspTagReplyAccepted r (h.log a) h.report then h.test (h.input a ⊗ₖ h.reference) else 0

noncomputable def total (h : RSPTagPhysicalHistory r S R) : ℝ :=
  ∑ a, h.test (h.input a ⊗ₖ h.reference)

theorem total_nonneg (h : RSPTagPhysicalHistory r S R) : 0 ≤ h.total :=
  Finset.sum_nonneg fun a _ => h.mass_nonneg a

private def edgePass (h : RSPTagPhysicalHistory r S R) (i : Fin (pairCount r S))
    (a : RSPTagPairLabel) : Bool := rspTagEdgeAccepted a.1 a.2 (bitX h i) (bitZ h i)

private theorem passes (h : RSPTagPhysicalHistory r S R) (a : Fin (pairCount r S) → RSPTagPairLabel)
    (hp : rspTagReplyAccepted r (h.log a) h.report = true) (i : Fin (pairCount r S)) :
    h.edgePass i (a i) = true := by
  have he := rspTagReplyAccepted_edge hp (edge i)
  dsimp only at he
  rw [(h.labels_at a i).1, (h.labels_at a i).2] at he
  exact he

private theorem filtered_input (h : RSPTagPhysicalHistory r S R)
    (a : Fin (pairCount r S) → RSPTagPairLabel) :
    tagTensor _ (fun i => if h.edgePass i (a i) then rspTagPairInput (left h i) (right h i) (a i) else 0) =
      if ∀ i, h.edgePass i (a i) = true then h.input a else 0 := by
  classical
  by_cases hp : ∀ i, h.edgePass i (a i) = true
  · rw [if_pos hp]
    simp only [hp, if_true, input]
  · rw [if_neg hp]
    obtain ⟨i, hi⟩ := not_forall.mp hp
    ext x y
    rw [tagTensor_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [if_neg hi, Matrix.zero_apply]

/-- The relative tag acceptance bound on the literal full-width raw report.
The retained original ports form disjoint physical pairs, and checking
additional ports incident to a designated defect only decreases the mass. -/
theorem accepted_le (h : RSPTagPhysicalHistory r S R) :
    h.accepted ≤ (24 / 25 : ℝ) ^ (mggGraph r).disagreements S h.orientation * h.total := by
  classical
  let b := left h
  let c := right h
  have hDrop : h.accepted ≤ ∑ a : Fin (pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.edgePass i (a i) = true then h.test (h.input a ⊗ₖ h.reference) else 0 := by
    apply Finset.sum_le_sum
    intro a _
    by_cases hp : rspTagReplyAccepted r (h.log a) h.report = true
    · rw [if_pos hp, if_pos (h.passes a hp)]
    · rw [if_neg hp]
      split <;> first | exact h.mass_nonneg a | exact le_rfl
  have hAvg : (∑ a, h.input a) = tagPairsReference (pairCount r S) := by
    unfold input tagPairsReference
    rw [tagTensor_sum_independent]
    simp only [rspTagPairInput_sum]
  have hPassAvg : (∑ a : Fin (pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.edgePass i (a i) = true then h.input a else 0) =
      tagPairsAccepted (pairCount r S) b c (bitX h) (bitZ h) sourceAxisF sourceAxisG := by
    simp_rw [← h.filtered_input]
    rw [tagTensor_sum_independent (pairCount r S) (fun i a =>
      if h.edgePass i a then rspTagPairInput (left h i) (right h i) a else 0)]
    unfold tagPairsAccepted
    congr 1
    funext i
    exact rspTagPairInput_pass_sum (left h i) (right h i) (bitX h i) (bitZ h i)
  have hTestPass : (∑ a : Fin (pairCount r S) → RSPTagPairLabel,
      if ∀ i, h.edgePass i (a i) = true then h.test (h.input a ⊗ₖ h.reference) else 0) =
      h.test (tagPairsAccepted (pairCount r S) b c (bitX h) (bitZ h) sourceAxisF sourceAxisG ⊗ₖ h.reference) := by
    rw [← hPassAvg, rspTag_sum_kronecker, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  have hTestAll : h.test (tagPairsReference (pairCount r S) ⊗ₖ h.reference) = h.total := by
    rw [← hAvg, rspTag_sum_kronecker, map_sum, total]
  refine hDrop.trans ?_
  rw [hTestPass, ← hTestAll, ← rspCheckedTagEdge_disagreements, ← tagEdgeFactor_prod (pairCount r S) b c]
  exact tagPairs_history_bound _ b c (bitX h) (bitZ h) sourceAxisF sourceAxisG
    h.reference h.reference_nonneg h.test h.test_monotone

end RSPTagPhysicalHistory

variable {X R : Type*} [Fintype R]

/-- The complete-history relative bound for the original literal Bell check.
All other tests and weights may depend on the history and the copied flags. -/
theorem rspTagPhysicalHistory_weighted (H : X → RSPTagPhysicalHistory r S R)
    (α t : ℝ) (hα : 0 ≤ α) (hG : (mggGraph r).HasEdgeExpansion α)
    (hDegree : ∀ v, (mggGraph r).degree v ≤ 8)
    (histories : Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ histories.filter (fun x => t ≤ tagMinority S (H x).orientation), w x * (H x).accepted) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ x ∈ histories, w x * (H x).total :=
  weighted_tag_relative_bound (mggGraph r) S α t hα hG hDegree histories
    (fun x => (H x).orientation) w (fun x => (H x).accepted) (fun x => (H x).total) hw
    (fun x => (H x).total_nonneg) (fun x => (H x).accepted_le)

end

end QSampVerif.HNTest
