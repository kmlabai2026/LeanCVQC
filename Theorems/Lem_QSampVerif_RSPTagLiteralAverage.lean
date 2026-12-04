import Theorems.Lem_QSampVerif_TagComposition
import Theorems.Lem_QSampVerif_RSPTagTableAccept

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder

/-- The two private labels of one original Bell check, before relabeling. -/
abbrev RSPTagPairLabel := (Axis × Bool) × (Axis × Bool)

/-- A successful original Bell reply passes each scheduled edge predicate, using
exactly the report bits and the tag ports consumed by the original verifier. -/
theorem rspTagReplyAccepted_edge {r : ℕ} [NeZero r] {log : RSPAttemptLog} {raw : Str}
    (h : rspTagReplyAccepted r log raw = true) (e : RSPTagEdge r) :
    let j := rspTagEdgeReportIndex r e
    rspTagEdgeAccepted (rspTagPrivateLabel r log (rspTagPort r (e, false)))
      (rspTagPrivateLabel r log (rspTagPort r (e, true)))
      (raw.getD j false) (raw.getD (j+1) false) = true := by
  dsimp only
  unfold rspTagReplyAccepted at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  let x : Fin r := ⟨e.1.1.val, ZMod.val_lt e.1.1⟩
  let y : Fin r := ⟨e.1.2.val, ZMod.val_lt e.1.2⟩
  have hAt := h.2 x y e.2
  rw [show (x.val : ZMod r) = e.1.1 from ZMod.natCast_zmod_val _,
    show (y.val : ZMod r) = e.1.2 from ZMod.natCast_zmod_val _, Prod.eta] at hAt
  exact hAt

private theorem rspTagEdgeAccepted_iff (l r : Axis × Bool) (x z : Bool) :
    rspTagEdgeAccepted l r x z = true ↔
      (l.1 = r.1 ∧ l.1.val < 3 → xor l.2 r.2 = tagReport x z l.1) := by
  obtain ⟨i,u⟩ := l
  obtain ⟨j,v⟩ := r
  by_cases h : i = j
  · subst j
    rw [rspTagEdgeAccepted_equal]
    fin_cases i <;> simp [X, Y, Z, tagReport, Fin.ext_iff]
  · rw [rspTagEdgeAccepted_mixed _ _ _ _ h]
    simp [h]

/-- The physical input for one pair with its uniform probability, keeping the
unrelabeled private verifier records and the two copied conjugation flags. -/
noncomputable def rspTagPairInput (b c : Bool) (l : RSPTagPairLabel) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 100 : ℂ) • (orientedSourceTagState b l.1 ⊗ₖ orientedSourceTagState c l.2)

theorem rspTagPairInput_nonneg (b c : Bool) (l : RSPTagPairLabel) : 0 ≤ rspTagPairInput b c l := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.smul
  · exact (Matrix.nonneg_iff_posSemidef.mp (orientedSourceTagState_nonneg b l.1)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (orientedSourceTagState_nonneg c l.2))
  · norm_num [Complex.nonneg_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem rspTag_sum_kronecker {I A B : Type*} [Fintype I]
    (F : I → Matrix A A ℂ) (G : Matrix B B ℂ) :
    (∑ i, F i) ⊗ₖ G = ∑ i, F i ⊗ₖ G := by
  ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kronecker_sum {I A B : Type*} [Fintype I]
    (F : Matrix A A ℂ) (G : I → Matrix B B ℂ) :
    F ⊗ₖ (∑ i, G i) = ∑ i, F ⊗ₖ G i := by
  ext ⟨x₁,x₂⟩ ⟨y₁,y₂⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.mul_sum]

private theorem orientedSourceTagState_sum_labels (b : Bool) :
    (∑ l : Axis × Bool, orientedSourceTagState b l) = (5 : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [orientedSourceTagState_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rfl

theorem rspTagPairInput_sum (b c : Bool) :
    (∑ l : RSPTagPairLabel, rspTagPairInput b c l) = (1 / 4 : ℂ) • 1 := by
  rw [Fintype.sum_prod_type]
  simp only [rspTagPairInput, ← Finset.smul_sum, ← kronecker_sum, ← rspTag_sum_kronecker,
    orientedSourceTagState_sum_labels, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul]
  norm_num

/-- The exact accepted input average of the original two-axis Bell predicate. -/
theorem rspTagPairInput_pass_sum (b c x z : Bool) :
    (∑ l : RSPTagPairLabel, if rspTagEdgeAccepted l.1 l.2 x z then rspTagPairInput b c l else 0) =
      tagEdgeAverage b c x z sourceAxisF sourceAxisG sourceAxisF sourceAxisG := by
  rw [← tagEdgeAverage_eq_orientedSourceTags, Fintype.sum_prod_type]
  simp only [rspTagPairInput]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  exact if_congr (rspTagEdgeAccepted_iff l r x z) rfl rfl

end QSampVerif.HNTest
