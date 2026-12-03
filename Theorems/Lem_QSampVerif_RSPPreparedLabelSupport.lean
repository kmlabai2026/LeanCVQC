import Theorems.Lem_QSampVerif_HNSourceBankPreparationTest

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- Every ideal nine-bit preparation label has a realizable original
ciphertext report once correctness error is below its ideal marginal
mass. The witness uses honest generation and encryption coins and a
report within the original output cap. -/
theorem sourcePreparedLabel_realized {S : QFHEScheme} (κ L cap : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hε : ε < (1/512 : ℝ))
    (hDepth : depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (W : Fin 9 → Axis) (b : Qubits 9)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      (S.eval keys.2 sourceCircuit.code ct).outW.length ≤ cap) :
    ∃ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (raw : Str),
      let keys := S.gen κ L (List.ofFn g)
      let x := (preparationQuestion 9 W).fixedCode (Question.frameWidth 9)
      let ct := S.enc κ keys.1 x (List.ofFn e)
      raw.length ≤ cap ∧ sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) raw = List.ofFn b := by
  let q := preparationQuestion 9 W
  let x := q.fixedCode (Question.frameWidth 9)
  let lab := List.ofFn b
  let test (y : Str) : Matrix (Qubits 9) (Qubits 9) ℂ := if y = lab then 1 else 0
  have hFit : 2*q.code.length+1 ≤ Question.frameWidth 9 := q.code_fits_of_jointSize (by change 0 ≤ 3; decide)
  have hx : x.length = Question.frameWidth 9 := q.fixedCode_length _ hFit
  have hIn : x.length = sourceCircuit.inW.length := by
    rw [hx, show sourceCircuit.inW.length = Question.frameWidth 9 from aliceCircuit_input_length ..]
  have hTest (y : Str) : (test y).PosSemidef ∧ (1-test y).PosSemidef := by
    by_cases h : y = lab
    · simp only [test,if_pos h,sub_self]
      exact ⟨Matrix.PosSemidef.one,Matrix.PosSemidef.zero⟩
    · simp only [test,if_neg h,sub_zero]
      exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one⟩
  have hC := hCorrect sourceCircuit sourceCircuit_valid hDepth hSize x hIn 11 (sourceEPR sourceCircuit.k)
    (sourceEPR_normalized sourceCircuit.k) (fun y => liftBankMatrix (test y)) (fun y => liftBankMatrix_effect _ (hTest y))
  have hIdeal : idealTest sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y)) = 1/512 := by
    rw [sourceIdealBankTest_eq W test]
    change (∑ v : Qubits 9, referenceScore (((2 : ℂ)⁻¹ ^ 9) • sourceBankState W v) (test (List.ofFn v))) = _
    rw [Finset.sum_eq_single b]
    · simp [test,lab,referenceScore,Matrix.trace_smul,sourceBankState_trace]
      norm_num
    · intro a _ ha
      have hneq : List.ofFn a ≠ lab := fun he => ha (List.ofFn_injective he)
      simp only [test,if_neg hneq,referenceScore,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    · simp
  let val := S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y))
  have hLower : -ε ≤ val - idealTest sourceCircuit x (sourceEPR sourceCircuit.k)
    (fun y => liftBankMatrix (test y)) := (abs_le.mp hC).1
  have hBound : -ε ≤ val-1/512 := hLower.trans_eq (congrArg (fun u => val-u) hIdeal)
  have hPos : 0 < val := by linarith only [hBound,hε]
  by_contra hNone
  have hz : S.realTest κ L sourceCircuit x (sourceEPR sourceCircuit.k) (fun y => liftBankMatrix (test y)) = 0 := by
    unfold QFHEScheme.realTest
    rw [Finset.sum_eq_zero]
    · simp
    intro g _
    rw [Finset.sum_eq_zero]
    · simp
    intro e _
    let keys := S.gen κ L (List.ofFn g)
    let ct := S.enc κ keys.1 x (List.ofFn e)
    let E := S.eval keys.2 sourceCircuit.code ct
    change evalTest S E sourceCircuit.k (sourceEPR sourceCircuit.k) keys.1 _ = 0
    unfold evalTest
    apply Finset.sum_eq_zero
    intro a _
    let raw := List.ofFn a
    let e' : Qubits (S.encCoins κ (Question.frameWidth 9)) := fun i => e (Fin.cast (congrArg (S.encCoins κ) hx).symm i)
    have hEnc : List.ofFn e' = List.ofFn e := by
      apply List.ext_getElem
      · simp only [List.length_ofFn,hx]
      · intro i hi hj
        rw [List.getElem_ofFn,List.getElem_ofFn]
        rfl
    have hOut : E.outW.length ≤ cap := by
      have h := hCap g e'
      dsimp only at h
      rw [hEnc] at h
      exact h
    have hDecode : sourceFirstDecoder sourceCircuit.code S keys.1 x (tup [keys.2,ct]) raw = S.dec keys.1 raw := by
      unfold sourceFirstDecoder
      rw [decodeFirstReply_tup,decodeFirstReport,firstCiphertext_short]
      simp only [raw,List.length_ofFn]
      exact le_rfl
    have hNot : S.dec keys.1 raw ≠ lab := by
      intro he
      apply hNone
      refine ⟨g,e',raw,by simpa only [raw,List.length_ofFn] using hOut,?_⟩
      change sourceFirstDecoder sourceCircuit.code S keys.1 x
        (tup [keys.2,S.enc κ keys.1 x (List.ofFn e')]) raw = lab
      rw [hEnc]
      exact hDecode.trans he
    change expR _ (liftBankMatrix (test (S.dec keys.1 raw))) = 0
    have hZero : liftBankMatrix (test (S.dec keys.1 raw)) = 0 := by
      ext i j
      simp [liftBankMatrix,test,hNot]
    simp [hZero,expR]
  exact (lt_irrefl 0) (hPos.trans_eq hz)

end QSampVerif.HNTest
