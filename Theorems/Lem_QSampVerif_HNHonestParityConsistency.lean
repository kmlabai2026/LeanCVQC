import Theorems.Lem_QSampVerif_HNHonestSmallLarge
import Theorems.Lem_QSampVerif_HNPerfectBasisScore

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

theorem parityWithAux_square (w : Basis 9) (m : Qubits 9) :
    parityWithAux w m * parityWithAux w m = 1 := by
  let C := Steane.embedCircuit bankPrefix [parityWord (w, m)]
  have hC : nativeSeedMatrix (Nat.le_refl 11) C = parityWithAux w m := parityWithAux_matrix_native w m
  have h := nativeSeedMatrix_isometry (Nat.le_refl 11) C
  rwa [hC, parityWithAux_hermitian w m] at h

/-- The projected data-space operator for a native parity report. -/
def parityProjector (w : Basis 9) (m : Qubits 9) (s : Bool) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  (2 : ℂ)⁻¹ • (1 + answerSign s • parityWithAux w m)

theorem parityProjector_hermitian (w : Basis 9) (m : Qubits 9) (s : Bool) :
    (parityProjector w m s)ᴴ = parityProjector w m s := by
  cases s <;> simp [parityProjector, answerSign, Matrix.conjTranspose_smul, parityWithAux_hermitian]

theorem parityProjector_orthogonal (w : Basis 9) (m : Qubits 9) (a b : Bool) (hn : a ≠ b) :
    parityProjector w m a * parityProjector w m b = 0 := by
  let P := parityWithAux w m
  have hSq : P * P = 1 := parityWithAux_square w m
  have hPlus : (1 + P) * (1 + -P) = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, hSq]
    abel
  have hMinus : (1 + -P) * (1 + P) = 0 := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, hSq]
    abel
  dsimp only [P] at hPlus hMinus
  cases a <;> cases b <;> try contradiction
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.mul_smul, hPlus, smul_zero]
  · simp only [parityProjector, answerSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul,
      Matrix.smul_mul, Matrix.mul_smul, hMinus, smul_zero]

def cleanParityReport (x : Qubits secondBodyWidth) : Prop :=
  ∀ j : Fin secondBodyWidth, 11 ≤ j.val → Function.update x parityProbe.control false j = false

private theorem read_reset (x : Qubits secondBodyWidth) :
    Function.update x parityProbe.control false ∘ dataPrefix = x ∘ dataPrefix := by
  funext j
  have hj : dataPrefix j ≠ parityProbe.control := by
    intro he
    have hv := congrArg Fin.val he
    change j.val = 12 at hv
    have hi := j.isLt
    omega
  exact Function.update_of_ne hj false x

theorem parityProbe_seed_matrix (w : Basis 9) (m : Qubits 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m))) x i =
      if cleanParityReport x then parityProjector w m (x parityProbe.control) (x ∘ dataPrefix) i else 0 := by
  let y := Function.update x parityProbe.control false
  rw [wordMeasurement_seed_entry basisBodyFit parityProbe (by decide) (by decide)]
  by_cases hs : x parityProbe.scratch = true
  · have hClean : ¬cleanParityReport x := by
      intro hh
      have he := hh parityProbe.scratch (by decide)
      rw [Function.update_of_ne parityProbe.distinct.symm, hs] at he
      exact Bool.noConfusion he
    rw [if_pos hs, if_neg hClean]
  · rw [if_neg hs]
    change (nativeSeedMatrix basisBodyFit [] y i +
      answerSign (x parityProbe.control) * nativeSeedMatrix basisBodyFit
        [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] y i) / 2 = _
    rw [nativeSeedMatrix_apply basisBodyFit [] y i, placed_parity_coefficient w m y i]
    change (auxiliarySeed basisBodyFit (Pi.single i 1) y +
      answerSign (x parityProbe.control) * auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y) / 2 = _
    by_cases hClean : cleanParityReport x
    · rw [if_pos hClean]
      have hA : auxiliarySeed basisBodyFit (Pi.single i 1) y =
          (Pi.single i 1 : QState 11) (y ∘ dataPrefix) := if_pos hClean
      have hB : auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y =
          parityWithAux w m (y ∘ dataPrefix) i := if_pos hClean
      rw [hA, hB, show y ∘ dataPrefix = x ∘ dataPrefix from read_reset x]
      have hId (a : Qubits 11) : (Pi.single i 1 : QState 11) a = (1 : Matrix (Qubits 11) (Qubits 11) ℂ) a i := by
        by_cases hi : a = i
        · subst a
          simp
        · rw [Pi.single_eq_of_ne hi, Matrix.one_apply_ne hi]
      rw [hId, parityProjector]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    · have hA : auxiliarySeed basisBodyFit (Pi.single i 1) y = 0 := if_neg hClean
      have hB : auxiliarySeed basisBodyFit (fun z => parityWithAux w m z i) y = 0 := if_neg hClean
      rw [if_neg hClean, hA, hB, mul_zero, add_zero, zero_div]

private theorem parityProbe_agrees (w : Basis 9) (m : Qubits 9) (x y : Qubits secondBodyWidth)
    (h : x parityProbe.control ≠ y parityProbe.control) :
    let U := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m)))
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U U y x = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [parityProbe_seed_matrix w m]
  by_cases hx : cleanParityReport x
  · by_cases hy : cleanParityReport y
    · simp only [if_pos hx, if_pos hy]
      have H (i : Qubits 11) :
          star (parityProjector w m (x parityProbe.control) (x ∘ dataPrefix) i) =
            parityProjector w m (x parityProbe.control) i (x ∘ dataPrefix) :=
        congrFun (congrFun (parityProjector_hermitian w m (x parityProbe.control)) i) _
      simp_rw [H]
      rw [← Matrix.mul_apply, parityProjector_orthogonal w m _ _ h.symm, Matrix.zero_apply, mul_zero]
    · simp only [if_neg hy, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [if_neg hx, star_zero, mul_zero, Finset.sum_const_zero]

private def sameParityTrial (w : Basis 9) (m : Qubits 9) : Trial 9 :=
  ⟨.small (parityLabel w m), .small (parityLabel w m), fun a b => a == b⟩

private theorem sameParity_accept (w : Basis 9) (m : Qubits 9) (x y : Qubits secondBodyWidth)
    (h : x parityProbe.control = y parityProbe.control) :
    (sameParityTrial w m).acceptsReport (bodyReport x) (bodyReport y) = true := by
  have hRead (x : Qubits secondBodyWidth) : (bodyReport x).take 1 = [x parityProbe.control] := by
    change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
    rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
    rfl
  change (sameParityTrial w m).accepts ((bodyReport x).take 1) ((bodyReport y).take 1) = true
  rw [hRead, hRead, h]
  simp [Trial.accepts, sameParityTrial, Question.answerBits]

/-- Either marginal of a single-parity consistency trial has perfect
agreement with its actual native conjugate on the shared source. -/
theorem idealSameParity_perfect (w : Basis 9) (m : Qubits 9) (h : (sameParityTrial w m).WithinFrame) :
    idealSourceTrialScore (sameParityTrial w m) h = 1 := by
  let A := wordMeasurement parityProbe (observableWord (parityLabel w m))
  let U := nativeSeedMatrix basisBodyFit A
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let q := sameParityTrial w m
  have hFirst : questionCircuit secondLayout q.first (secondQuestion_fits _ h.1).1 = A :=
    probe_for_parity w m _
  have hSecond : questionCircuit secondLayout q.second (secondQuestion_fits _ h.2).1 = A :=
    probe_for_parity w m _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass A A]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if q.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : q.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U U y x = 0 := parityProbe_agrees w m x y (fun h => hAccept (sameParity_accept w m x y h))
    simp [hz]

theorem idealSmallLarge_wrapper_perfect (w : Basis 9) (m : Qubits 9) (s t : Bool)
    (h : (wrapConsistency (smallLarge w m) s t).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (smallLarge w m) s t) h = 1 := by
  cases s
  · exact idealSmallLarge_perfect w m h
  · cases t
    · exact idealSameParity_perfect w m h
    · exact idealEqualBasis_perfect w h

end

end QSampVerif.HNTest.NativeMeasurement
