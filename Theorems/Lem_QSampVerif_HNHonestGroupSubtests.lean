import Theorems.Lem_QSampVerif_HNHonestParityProduct
import Theorems.Lem_QSampVerif_HNHonestJointParityConsistency
import Theorems.Lem_QSampVerif_HNEvenProductSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem evenMask_even {n : ℕ} (v : Qubits n) : Even (hammingWeight (evenMask v)) := by
  have hv : dotBits (evenMask v) (evenMask v) = false := by
    change (∑ i : Fin (n + 1), (evenMask v i && evenMask v i)) = false
    rw [Fin.sum_univ_castSucc]
    simp [evenMask, dotBits, Bool.and_self]
    cases (∑ i, v i) <;> decide
  have hWeight := dotBits_self_toNat (evenMask v)
  rw [hv] at hWeight
  exact Nat.even_iff.mpr hWeight.symm

theorem idealProductRelation_wrapper_perfect (z x y : Axis) (m : Qubits 9) (single second consistent marginal : Bool)
    (h : (wrapConsistency (productRelation z x y m single second) consistent marginal).WithinFrame)
    (hProd : parityWithAux (.pure z) m * parityWithAux (.pure x) m =
      answerSign ((hammingWeight m / 2) % 2 == 1) • parityWithAux (.pure y) m) :
    idealSourceTrialScore (wrapConsistency (productRelation z x y m single second) consistent marginal) h = 1 := by
  cases consistent
  · exact idealProductRelation_perfect z x y m single second h hProd
  · cases marginal
    · have hComm := parityWithAux_commute_of_product (.pure z, m) (.pure x, m) (.pure y, m) _ hProd
      cases single
      · exact idealSameJointParity_perfect (.pure z, m) (.pure x, m) h hComm
      · exact idealSameJointParity_perfect (.pure z, m) (.pure x, m) h hComm
    · cases single
      · exact idealEqualBasis_perfect (.pure y) h
      · exact idealEqualBasis_perfect (.pure (if second then x else z)) h

theorem idealCommutationRelation_smallLarge (w : Fin 3 → Axis) (c : SourceTestCoins)
    (hBit : c.relationBit = false) (h : (commutationRelation w c).WithinFrame) :
    idealSourceTrialScore (commutationRelation w c) h = 1 := by
  have he : commutationRelation w c =
      wrapConsistency (smallLarge (.pure (w c.ax₁)) c.mask) c.consistent c.secondMarginal := by
    simp [commutationRelation, hBit]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealSmallLarge_wrapper_perfect (.pure (w c.ax₁)) c.mask c.consistent c.secondMarginal) he.symm h

theorem idealCommutationRelation_commute (g : Bool) (c : SourceTestCoins)
    (hBit : c.relationBit = true) (hDot : dotBits c.mask c.otherMask = false)
    (h : (commutationRelation (sourceAxes g) c).WithinFrame) :
    idealSourceTrialScore (commutationRelation (sourceAxes g) c) h = 1 := by
  let p : ParityLabel 9 := (.pure (sourceAxes g c.ax₁), c.mask)
  let q (j : Fin 3) : ParityLabel 9 := (.pure (sourceAxes g j), c.otherMask)
  have hSelected : ∃ j : Fin 3, j ≠ c.ax₁ ∧ commutationRelation (sourceAxes g) c =
      wrapConsistency (commutation (.parity p) (.parity (q j)) c.commutation.takeSecond)
        c.commutation.consistent c.commutation.secondMarginal := by
    refine ⟨_, distinctIndex_ne c.ax₁ c.ax₂, ?_⟩
    simp [commutationRelation, hBit, hDot]
    rfl
  obtain ⟨j, hj, hTrial⟩ := hSelected
  have hSwap := parityMatrix_group_swap g c.ax₁ j hj.symm c.mask c.otherMask
  dsimp only at hSwap
  rw [hDot] at hSwap
  have hComm : parityWithAux p.1 p.2 * parityWithAux (q j).1 (q j).2 =
      parityWithAux (q j).1 (q j).2 * parityWithAux p.1 p.2 := by
    have hLift := parityWithAux_swap p (q j) (answerSign false) hSwap
    simpa only [answerSign, Bool.false_eq_true, if_false, one_smul] using hLift
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealCommutationParity_wrapper_perfect p (q j) c.commutation.takeSecond
      c.commutation.consistent c.commutation.secondMarginal ht hComm) hTrial.symm h

theorem idealCliffordConjugation_smallLarge (c : SourceTestCoins) (hItem : c.conjugationItem = 1)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  let basis : Fin 5 → Basis 9 := ![.mixed (mixedFromBits X Y c.mask), .pure X, .pure Y, .pure G, .pure F]
  have he : cliffordConjugation c =
      wrapConsistency (smallLarge (basis c.pureAxis) c.otherMask) c.consistent c.secondMarginal := by
    simp [cliffordConjugation, hItem]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealSmallLarge_wrapper_perfect (basis c.pureAxis) c.otherMask c.consistent c.secondMarginal) he.symm h

theorem idealCliffordConjugation_mixedBasis (c : SourceTestCoins) (hItem : c.conjugationItem = 2)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  let w := if c.selectBit then Y else X
  let ww := mixedFromBits X Y c.mixedXY
  have he : cliffordConjugation c =
      wrapConsistency (mixedBasis w ww) c.consistent c.secondMarginal := by
    simp [cliffordConjugation, hItem]
    rfl
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (idealMixedBasis_wrapper_perfect w ww c.consistent c.secondMarginal) he.symm h

theorem idealCliffordGroup_XZProduct (c : SourceTestCoins) (hItem : c.groupItem = 2)
    (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  let m := evenMask c.evenSeed
  have he : cliffordGroup c =
      wrapConsistency (productRelation X Z Y m c.relationBit c.selectBit) c.consistent c.secondMarginal := by
    simp [cliffordGroup, hItem]
    rfl
  have hProd := parityWithAux_product (.pure X, m) (.pure Z, m) (.pure Y, m) _
    (parityMatrix_xz_even m (evenMask_even c.evenSeed))
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealProductRelation_wrapper_perfect X Z Y m c.relationBit c.selectBit c.consistent c.secondMarginal ht hProd)
    he.symm h

theorem idealCliffordGroup_GZProduct (c : SourceTestCoins) (hItem : c.groupItem = 3)
    (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  let m := evenMask c.evenSeed
  have he : cliffordGroup c =
      wrapConsistency (productRelation G Z F m c.relationBit c.selectBit) c.consistent c.secondMarginal := by
    simp [cliffordGroup, hItem]
    rfl
  have hProd := parityWithAux_product (.pure G, m) (.pure Z, m) (.pure F, m) _
    (parityMatrix_gz_even m (evenMask_even c.evenSeed))
  exact Eq.ndrec (motive := fun t => ∀ ht : t.WithinFrame, idealSourceTrialScore t ht = 1)
    (fun ht => idealProductRelation_wrapper_perfect G Z F m c.relationBit c.selectBit c.consistent c.secondMarginal ht hProd)
    he.symm h

end

end QSampVerif.HNTest.NativeMeasurement
