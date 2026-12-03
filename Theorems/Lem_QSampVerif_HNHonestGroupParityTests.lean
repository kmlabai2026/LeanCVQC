import Theorems.Lem_QSampVerif_HNHonestMagicSquare
import Theorems.Lem_QSampVerif_HNHonestGroupSubtests

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

theorem idealCommutationRelation_anticommute (g : Bool) (c : SourceTestCoins)
    (hBit : c.relationBit = true) (hDot : dotBits c.mask c.otherMask = true)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  let p : ParityLabel 9 := (.pure (sourceAxes g c.ax₁), c.mask)
  let q (j : Fin 3) : ParityLabel 9 := (.pure (sourceAxes g j), c.otherMask)
  have hSelected : ∃ j : Fin 3, j ≠ c.ax₁ ∧ commutationRelation (sourceAxes g) c =
      wrapConsistency (anticommutation (.parity p) (.parity (q j)) c.commutation.row c.commutation.column
        c.commutation.useColumn) c.commutation.consistent c.commutation.secondMarginal := by
    refine ⟨_, distinctIndex_ne c.ax₁ c.ax₂, ?_⟩
    simp [commutationRelation, hBit, hDot]
    rfl
  obtain ⟨j, hj, hTrial⟩ := hSelected
  have hSwap := parityMatrix_group_swap g c.ax₁ j hj.symm c.mask c.otherMask
  dsimp only at hSwap
  rw [hDot, show answerSign true = -1 from rfl, neg_one_smul] at hSwap
  have hPair := magicSquarePair_parity p (q j) hSwap
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealAnticommutation_wrapper_perfect (.parity p) (.parity (q j)) hPair c.commutation.row
      c.commutation.column c.commutation.useColumn c.commutation.consistent c.commutation.secondMarginal ht) hTrial.symm h

/-- Both tested groups use the honest parity, commutation or Magic Square
instruments selected by the actual finite sampler. -/
theorem idealCommutationRelation_perfect (g : Bool) (c : SourceTestCoins)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  cases hb : c.relationBit
  · exact idealCommutationRelation_smallLarge (sourceAxes g) c hb h
  · cases hd : dotBits c.mask c.otherMask
    · exact idealCommutationRelation_commute g c hb hd h
    · exact idealCommutationRelation_anticommute g c hb hd h

theorem idealCliffordGroup_axisCommutation (c : SourceTestCoins) (g : Bool)
    (hg : c.groupItem = if g then 1 else 0) (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  have he : cliffordGroup c = commutationRelation (sourceAxes g) c := by
    cases g
    · have h0 : c.groupItem = 0 := hg
      simp [cliffordGroup, h0, sourceAxes]
    · have h1 : c.groupItem = 1 := hg
      simp [cliffordGroup, h1, sourceAxes]
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealCommutationRelation_perfect g c) he.symm h

end

end QSampVerif.HNTest.NativeMeasurement
