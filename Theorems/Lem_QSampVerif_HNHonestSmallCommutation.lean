import Theorems.Lem_QSampVerif_HNNativeConditionalAlgebra

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem sourceAuxX_commutes (i j : Fin 11) (h : i ≠ j) :
    Commute (sourceAuxX i) (sourceAuxX j) := by
  show sourceAuxX i * sourceAuxX j = sourceAuxX j * sourceAuxX i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sourceAuxX_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec,
    Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]

private theorem sourceAuxXZ_commute (i j : Fin 11) (h : i ≠ j) :
    Commute (sourceAuxX i) (sourceAuxZ j) := by
  show sourceAuxX i * sourceAuxZ j = sourceAuxZ j * sourceAuxX i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec, sourceAuxZ_mulVec,
    sourceAuxZ_mulVec, sourceAuxX_mulVec, Function.update_of_ne h.symm]

private theorem sourceAuxZ_commutes (i j : Fin 11) : Commute (sourceAuxZ i) (sourceAuxZ j) := by
  show sourceAuxZ i * sourceAuxZ j = sourceAuxZ j * sourceAuxZ i
  apply matrix_eq_via_mulVec
  intro ψ
  funext z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxZ_mulVec,
    sourceAuxZ_mulVec, sourceAuxZ_mulVec, sourceAuxZ_mulVec]
  ac_rfl

theorem magicSquarePair_flags : MagicSquarePair .auxiliaryX .auxiliaryZ := by
  constructor <;> simp only [observableMatrix_flagX, observableMatrix_flagZ]
  · exact sourceAuxX_square _
  · exact sourceAuxZ_square _
  · exact sourceAuxX_commutes _ _ (by decide)
  · exact sourceAuxXZ_commute _ _ (by decide)
  · exact (sourceAuxXZ_commute _ _ (by decide)).symm
  · exact sourceAuxZ_commutes _ _
  · rw [sourceAux_anticommute conditionalFlag, neg_neg]

theorem idealSmallCommutation_perfect (p q : Small 9) (s : Bool)
    (h : (commutation p q s).WithinFrame)
    (hComm : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (commutation p q s) h = 1 := by
  let hPair : CommutingObservablePair (.small p) (.small q) :=
    ⟨observableSmall_square p, observableSmall_square q, hComm⟩
  cases s
  · apply idealPairSingle_of_projection (.small p) (.small q) (.small p) hPair _ h rfl rfl
    intro x y hBad
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ hPair _ _⟩
    intro hEq
    change (commutation p q false).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = false at hBad
    rw [take_pair, take_single] at hBad
    change (reportBit x 0 == reportBit y 0) = false at hBad
    simp [hEq] at hBad
  · apply idealPairSingle_of_projection (.small p) (.small q) (.small q) hPair _ h rfl rfl
    intro x y hBad
    refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ hPair _ _⟩
    intro hEq
    change (commutation p q true).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = false at hBad
    rw [take_pair, take_single] at hBad
    change (reportBit x 1 == reportBit y 0) = false at hBad
    simp [hEq] at hBad

theorem idealSmallCommutation_wrapper_perfect (p q : Small 9) (s consistent marginal : Bool)
    (h : (wrapConsistency (commutation p q s) consistent marginal).WithinFrame)
    (hComm : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (wrapConsistency (commutation p q s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealSmallCommutation_perfect p q s h hComm
  · cases marginal
    · exact idealSamePairObservables_perfect (.small p) (.small q)
        ⟨observableSmall_square p, observableSmall_square q, hComm⟩ h
    · cases s
      · exact idealSameObservable_perfect _ (observableSmall_square p) h
      · exact idealSameObservable_perfect _ (observableSmall_square q) h

theorem wrapConsistency_twice (t : Trial 9) (c s d m : Bool) :
    wrapConsistency (wrapConsistency t c s) d m =
      wrapConsistency t (c || d) (if c then s else m) := by
  cases c <;> cases d <;> cases s <;> cases m <;> rfl

end

end QSampVerif.HNTest.NativeMeasurement
