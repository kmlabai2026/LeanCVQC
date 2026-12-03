import Theorems.Lem_QSampVerif_HNNativeConditionalAlgebra

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private def productChoice (r : ParityLabel 9) (j : Fin 3) : Small 9 :=
  ![.parity r, .auxiliaryX, .productX r] j

private theorem productPair (r : ParityLabel 9) : CommutingObservablePair (.small (.parity r)) (.small .auxiliaryX) :=
  ⟨observableSmall_square _, observableSmall_square _, by
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X r conditionalFlag (by decide)⟩

private theorem productXCharacterization_bits (r : ParityLabel 9) (j : Fin 3)
    (x y : Qubits secondBodyWidth) :
    (productXCharacterization r j).acceptsReport (bodyReport y) (bodyReport x) =
      (reportBit y 0 == if j = 0 then reportBit x 0 else if j = 1 then reportBit x 1
        else xor (reportBit x 0) (reportBit x 1)) := by
  change (productXCharacterization r j).accepts ((bodyReport y).take 1) ((bodyReport x).take 2) = _
  rw [take_single, take_pair]
  rfl

theorem idealProductXCharacterization_perfect (r : ParityLabel 9) (j : Fin 3)
    (h : (productXCharacterization r j).WithinFrame) :
    idealSourceTrialScore (productXCharacterization r j) h = 1 := by
  apply idealSinglePair_of_projection (.small (.parity r)) (.small .auxiliaryX) (.small (productChoice r j))
    (productPair r) _ h rfl rfl
  intro x y hBad
  rw [productXCharacterization_bits] at hBad
  fin_cases j
  · refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (productPair r) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ (productPair r) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨xor (reportBit x 0) (reportBit x 1), ?_, ?_⟩
    · intro hn
      simp [hn] at hBad
    · change observableMatrix (.small (.productX r)) * _ = _
      rw [observableMatrix_productX, ← observableMatrix_parity, ← observableMatrix_flagX]
      exact pairProjection_eigenProduct _ _ (productPair r) _ _

theorem idealProductXCharacterization_wrapper_perfect (r : ParityLabel 9) (j : Fin 3) (consistent marginal : Bool)
    (h : (wrapConsistency (productXCharacterization r j) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (productXCharacterization r j) consistent marginal) h = 1 := by
  cases consistent
  · exact idealProductXCharacterization_perfect r j h
  · cases marginal
    · exact idealSameObservable_perfect (.small (productChoice r j)) (observableSmall_square _) h
    · exact idealSamePairObservables_perfect _ _ (productPair r) h

private def conjugateChoice (a b : ParityLabel 9) (j : Fin 4) : Small 9 :=
  ![.parity a, .parity b, .conjugate a b, .auxiliaryZ] j

private theorem conjugatePair (p : ParityLabel 9) :
    CommutingObservablePair (.small (.parity p)) (.small .auxiliaryZ) :=
  ⟨observableSmall_square _, observableSmall_square _, by
    rw [observableMatrix_parity, observableMatrix_flagZ]
    exact parityWithAux_commutes_Z p conditionalFlag (by decide)⟩

private theorem conjugateCharacterization_bits (a b : ParityLabel 9) (j : Fin 4) (s : Bool)
    (x y : Qubits secondBodyWidth) :
    (conjugateCharacterization a b j s).acceptsReport (bodyReport y) (bodyReport x) =
      (if j = 0 then s || (reportBit y 0 == reportBit x 0)
      else if j = 1 then !s || (reportBit y 0 == reportBit x 0)
      else if j = 2 then (s != reportBit x 1) || (reportBit y 0 == reportBit x 0)
      else reportBit y 0 == reportBit x 1) := by
  change (conjugateCharacterization a b j s).accepts ((bodyReport y).take 1) ((bodyReport x).take 2) = _
  rw [take_single, take_pair]
  rfl

theorem idealConjugateCharacterization_perfect (a b : ParityLabel 9) (j : Fin 4) (s : Bool)
    (h : (conjugateCharacterization a b j s).WithinFrame) :
    idealSourceTrialScore (conjugateCharacterization a b j s) h = 1 := by
  let p := if s then b else a
  apply idealSinglePair_of_projection (.small (.parity p)) (.small .auxiliaryZ)
    (.small (conjugateChoice a b j)) (conjugatePair p) _ h rfl rfl
  intro x y hBad
  rw [conjugateCharacterization_bits] at hBad
  fin_cases j
  · have hs : s = false := by cases s <;> simp_all
    subst s
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad
  · have hs : s = true := by cases s <;> simp_all
    subst s
    refine ⟨reportBit x 0, ?_, pairProjection_eigenP _ _ (conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad
  · refine ⟨reportBit x 0, ?_, ?_⟩
    · intro hn
      simp [hn] at hBad
    · have hs : reportBit x 1 = s := by
        by_contra hne
        have hne' : (s != reportBit x 1) = true := bne_iff_ne.mpr (Ne.symm hne)
        simp [hne'] at hBad
      let J := pairProjection (.small (.parity p)) (.small .auxiliaryZ) (reportBit x 0) (reportBit x 1)
      have hSelect : observableMatrix (.small (.conjugate a b)) * J = observableMatrix (.small (.parity p)) * J := by
        unfold J pairProjection
        rw [hs, observableMatrix_conditional, observableMatrix_parity, observableProjector_flagZ,
          ← Matrix.mul_assoc, conditionalParity_chooses a b s, Matrix.mul_assoc]
      change observableMatrix (.small (.conjugate a b)) * J = _
      rw [hSelect]
      exact pairProjection_eigenP _ _ (conjugatePair p) _ _
  · refine ⟨reportBit x 1, ?_, pairProjection_eigenQ _ _ (conjugatePair p) _ _⟩
    intro hn
    simp [hn] at hBad

theorem idealConjugateCharacterization_wrapper_perfect (a b : ParityLabel 9) (j : Fin 4)
    (s consistent marginal : Bool) (h : (wrapConsistency (conjugateCharacterization a b j s) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (conjugateCharacterization a b j s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealConjugateCharacterization_perfect a b j s h
  · cases marginal
    · exact idealSameObservable_perfect (.small (conjugateChoice a b j)) (observableSmall_square _) h
    · exact idealSamePairObservables_perfect _ _ (conjugatePair (if s then b else a)) h

end

end QSampVerif.HNTest.NativeMeasurement
