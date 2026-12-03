import Theorems.Lem_QSampVerif_HNHonestConjugationReadouts
import Theorems.Lem_QSampVerif_HNHonestSmallCommutation
import Theorems.Lem_QSampVerif_HNNativeConjugationAxes
import Theorems.Lem_QSampVerif_HNHonestGroupParityTests

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix Classical

noncomputable section

private theorem perfect_of_eq {t u : Trial 9} (he : t = u) (h : t.WithinFrame)
    (hu : ∀ hw : u.WithinFrame, idealSourceTrialScore u hw = 1) :
    idealSourceTrialScore t h = 1 := by
  subst u
  exact hu h

private def nestedWrap (c : ConjugationCoins) (t : Trial 9) : Trial 9 :=
  wrapConsistency (wrapConsistency t c.commutation.consistent c.commutation.secondMarginal)
    c.consistent c.secondMarginal

private theorem nestedComm_perfect (c : ConjugationCoins) (p q : Small 9)
    (h : (nestedWrap c (commutation p q c.commutation.takeSecond)).WithinFrame)
    (hc : Commute (observableMatrix (.small p)) (observableMatrix (.small q))) :
    idealSourceTrialScore (nestedWrap c (commutation p q c.commutation.takeSecond)) h = 1 := by
  refine perfect_of_eq (wrapConsistency_twice _ _ _ _ _) h fun hw => ?_
  exact idealSmallCommutation_wrapper_perfect p q c.commutation.takeSecond
    (c.commutation.consistent || c.consistent)
    (if c.commutation.consistent then c.commutation.secondMarginal else c.secondMarginal) hw hc

private theorem nestedAnti_perfect (c : ConjugationCoins)
    (h : (nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
      c.commutation.row c.commutation.column c.commutation.useColumn)).WithinFrame) :
    idealSourceTrialScore (nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
      c.commutation.row c.commutation.column c.commutation.useColumn)) h = 1 := by
  refine perfect_of_eq (wrapConsistency_twice _ _ _ _ _) h fun hw => ?_
  exact idealAnticommutation_wrapper_perfect .auxiliaryX .auxiliaryZ magicSquarePair_flags
    c.commutation.row c.commutation.column c.commutation.useColumn
    (c.commutation.consistent || c.consistent)
    (if c.commutation.consistent then c.commutation.secondMarginal else c.secondMarginal) hw

private theorem conjugation_commutation_perfect (a b r : ParityLabel 9) (c : ConjugationCoins)
    (hPart : c.part = 0) (h : (conjugation a b r c).WithinFrame)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    idealSourceTrialScore (conjugation a b r c) h = 1 := by
  have hRel : c.relation = 0 ∨ c.relation = 1 ∨ c.relation = 2 ∨ c.relation = 3 ∨ c.relation = 4 := by omega
  rcases hRel with hr | hr | hr | hr | hr
  · have hEq : conjugation a b r c =
        nestedWrap c (commutation (.productX r) (.conjugate a b) c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    exact perfect_of_eq hEq h fun ht => nestedComm_perfect c _ _ ht (productX_commutes_conditional a b r hab)
  · have hEq : conjugation a b r c =
        nestedWrap c (anticommutation .auxiliaryX .auxiliaryZ
          c.commutation.row c.commutation.column c.commutation.useColumn) := by
      simp [conjugation, hPart, hr]
      rfl
    exact perfect_of_eq hEq h (nestedAnti_perfect c)
  · have hEq : conjugation a b r c =
        nestedWrap c (commutation (.parity a) .auxiliaryX c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine perfect_of_eq hEq h fun ht => nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X a conditionalFlag (by decide)
  · have hEq : conjugation a b r c =
        nestedWrap c (commutation (.parity b) .auxiliaryX c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine perfect_of_eq hEq h fun ht => nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagX]
    exact parityWithAux_commutes_X b conditionalFlag (by decide)
  · have hEq : conjugation a b r c =
        nestedWrap c (commutation (.parity r) .auxiliaryZ c.commutation.takeSecond) := by
      simp [conjugation, hPart, hr]
      rfl
    refine perfect_of_eq hEq h fun ht => nestedComm_perfect c _ _ ht ?_
    rw [observableMatrix_parity, observableMatrix_flagZ]
    exact parityWithAux_commutes_Z r conditionalFlag (by decide)

/-- The native EPR strategy wins every named branch of Protocol 4 and every
choice of its two consistency wrappers. -/
theorem idealConjugation_perfect (a b r : ParityLabel 9) (c : ConjugationCoins)
    (h : (conjugation a b r c).WithinFrame)
    (hab : parityWithAux r.1 r.2 * parityWithAux a.1 a.2 * parityWithAux r.1 r.2 = parityWithAux b.1 b.2) :
    idealSourceTrialScore (conjugation a b r c) h = 1 := by
  have hp : c.part = 0 ∨ c.part = 1 ∨ c.part = 2 := by omega
  rcases hp with hp | hp | hp
  · exact conjugation_commutation_perfect a b r c hp h hab
  · have he : conjugation a b r c =
        wrapConsistency (conjugateCharacterization a b c.conjugateQuestion c.takeB) c.consistent c.secondMarginal := by
      simp [conjugation, hp]
    exact perfect_of_eq he h (idealConjugateCharacterization_wrapper_perfect
      a b c.conjugateQuestion c.takeB c.consistent c.secondMarginal)
  · have he : conjugation a b r c =
        wrapConsistency (productXCharacterization r c.productQuestion) c.consistent c.secondMarginal := by
      simp [conjugation, hp]
    exact perfect_of_eq he h (idealProductXCharacterization_wrapper_perfect
      r c.productQuestion c.consistent c.secondMarginal)

theorem idealCliffordConjugation_perfect (c : SourceTestCoins)
    (h : (cliffordConjugation c).WithinFrame) :
    idealSourceTrialScore (cliffordConjugation c) h = 1 := by
  have hi : c.conjugationItem = 0 ∨ c.conjugationItem = 1 ∨ c.conjugationItem = 2 := by omega
  rcases hi with hi | hi | hi
  · let p := sourceConjugationLabels c.conjugationRelation c.mask c.otherMask
    have he : cliffordConjugation c = conjugation p.1 p.2.1 p.2.2 c.conjugation := by
      by_cases h₀ : c.conjugationRelation = 0
      · simp [p, cliffordConjugation, sourceConjugationLabels, hi, h₀]
      · by_cases h₁ : c.conjugationRelation = 1 <;>
          simp [p, cliffordConjugation, sourceConjugationLabels, hi, h₀, h₁]
    exact perfect_of_eq he h fun ht => idealConjugation_perfect p.1 p.2.1 p.2.2 c.conjugation ht
      (sourceConjugation_matrix c.conjugationRelation c.mask c.otherMask)
  · exact idealCliffordConjugation_smallLarge c hi h
  · exact idealCliffordConjugation_mixedBasis c hi h

/-- Exact completeness for the full finite dispatcher of Protocol 10. -/
theorem idealCliffordGroup_perfect (c : SourceTestCoins) (h : (cliffordGroup c).WithinFrame) :
    idealSourceTrialScore (cliffordGroup c) h = 1 := by
  have hi : c.groupItem = 0 ∨ c.groupItem = 1 ∨ c.groupItem = 2 ∨ c.groupItem = 3 ∨ c.groupItem = 4 := by omega
  rcases hi with hi | hi | hi | hi | hi
  · exact idealCliffordGroup_axisCommutation c false hi h
  · exact idealCliffordGroup_axisCommutation c true hi h
  · exact idealCliffordGroup_XZProduct c hi h
  · exact idealCliffordGroup_GZProduct c hi h
  · exact perfect_of_eq (by simp [cliffordGroup, hi]) h (idealCliffordConjugation_perfect c)

end

end QSampVerif.HNTest.NativeMeasurement
