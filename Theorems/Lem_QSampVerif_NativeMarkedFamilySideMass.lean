import Theorems.Lem_QSampVerif_NativeMarkedFamilyRecords
import Theorems.Lem_QSampVerif_NativeMarkedChartReply

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

private theorem bornWeight_completeKraus {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A]
    (K : I → Matrix B A ℂ) (hK : IsKrausFamily K) (ψ : A → ℂ) :
    (∑ i, bornWeight (K i *ᵥ ψ)) = bornWeight ψ := by
  let F : Matrix (I × B) A ℂ := Matrix.of fun p a => K p.1 p.2 a
  have hGram : Fᴴ * F = ∑ i, (K i)ᴴ * K i := by
    ext a b
    simp only [F,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  have hOne : Fᴴ * F = 1 := hGram.trans hK
  have hMass := bornWeight_isometry F hOne ψ
  unfold bornWeight at hMass ⊢
  rw [Fintype.sum_prod_type] at hMass
  exact hMass

/-- Projecting a full selected positive side, reconstructing the label
and applying the actual second raw-reply operation is trace
non-increasing. This includes any history-dependent selection of the
outer word and second message. -/
theorem nativeMarkedSelectedSideMass_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (good : Bool)
    (records : Finset (SourceRecord S κ L first)) (input : QState n)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting)
    (message : SourceRecord S κ L first → Str) :
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let respond (r : SourceRecord S κ L first) :=
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let set (r : SourceRecord S κ L first) := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    (∑ r ∈ records, ∑ label : Qubits 9, ∑ raw : Qubits next.outW.length,
      bornWeight (nativeMarkedRoundBranch next anchor (set r) true good (selected r) (message r) label raw (respond r))) ≤
        bornWeight input := by
  intro q respond set
  let B (r : SourceRecord S κ L first) := MarkedKeepLayout.signedBranch next anchor (set r) true good (respond r)
  let F (r : SourceRecord S κ L first) (s : Bool) := nativeDefectSideOperator S κ L first next anchor axes decode s r
  have hBranch (r : SourceRecord S κ L first) :
      (∑ label : Qubits 9, ∑ raw : Qubits next.outW.length, bornWeight
        (nativeMarkedRoundBranch next anchor (set r) true good (selected r) (message r) label raw (respond r))) =
        bornWeight (F r good *ᵥ input) := by
    rw [nativeMarkedRoundBranch_sum_bornWeight]
    rw [← signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode good r input]
    unfold bornWeight
    exact ((retainedLayoutBasis n).symm.sum_comp (fun x => ‖B r x‖^2)).symm
  have hFull := bornWeight_completeKraus (fun p : SourceRecord S κ L first × Bool => F p.1 p.2)
    (nativeDefectSideOperator_krausFamily S κ L first next anchor axes decode) input
  rw [Fintype.sum_prod_type] at hFull
  simp_rw [hBranch]
  calc
    _ ≤ ∑ r : SourceRecord S κ L first, bornWeight (F r good *ᵥ input) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ records)
      intro r _ _
      unfold bornWeight
      positivity
    _ ≤ (∑ r : SourceRecord S κ L first, ∑ s : Bool, bornWeight (F r s *ᵥ input)) := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.single_le_sum (f := fun s : Bool => bornWeight (F r s *ᵥ input))
        (by intro s _; unfold bornWeight; positivity) (Finset.mem_univ good)
    _ = _ := hFull

end QSampVerif.HNTest.NativeLabel
