import Theorems.Lem_QSampVerif_HNSourceCrossConsistency
import Theorems.Lem_QSampVerif_HNLargeParitySoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable def mixedParityMatrix {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseSign (Question.basis (.mixed axes)).code (parityReport ((reportMask (w := B.outW.length) a).map Fin.val))

def mixedParityWord {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) : Layered n :=
  B.nativeParityReflection (Question.basis (.mixed axes)).code (reportMask a)

theorem mixedParityWord_run {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) (z : QState n) :
    runLayered (mixedParityWord B axes a) z = mixedParityMatrix B axes a *ᵥ z := B.nativeParityReflection_run _ _ _

theorem mixedParityWord_numInstr_le {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    numInstr (mixedParityWord B axes a) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := by
  have h := B.nativeParityReflection_numInstr_le (Question.basis (.mixed axes)).code (reportMask a)
  have hl : (reportMask (w := B.outW.length) a).length ≤ B.outW.length := by
    unfold reportMask
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
  unfold mixedParityWord
  omega

theorem mixedParityMatrix_isometry {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a : Qubits 9) :
    (mixedParityMatrix B axes a)ᴴ * mixedParityMatrix B axes a = 1 := by
  unfold mixedParityMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

theorem mixedParityMatrix_xor {n : ℕ} (B : RoundStep n) (axes : Fin 9 → Axis) (a b : Qubits 9) :
    mixedParityMatrix B axes a * mixedParityMatrix B axes b = mixedParityMatrix B axes (fun i => xor (a i) (b i)) := by
  unfold mixedParityMatrix
  rw [B.responseSign_mul_xor]
  congr 1
  funext r
  exact (reportMask_parity_xor (w := B.outW.length) a b r).symm

private theorem mixedBasis_accepted_parity (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9)
    (hMask : ∀ i, a i = true → axes i = W) (u v : Str)
    (h : (mixedBasis W axes).acceptsReport u v = true) :
    dotBits (fun i => v.getD i.val false) a = dotBits (fun i => u.getD i.val false) a := by
  have h' : (mixedBasis W axes).accepts (u.take 9) (v.take 9) = true := h
  have eq := (mixedBasis_check W axes _ _).mp h'
  unfold dotBits
  apply Finset.sum_congr rfl
  intro i _
  cases ha : a i
  · simp
  · have hEq := eq.2.2 i (hMask i ha)
    change (u.take 9).getD i.val false = (v.take 9).getD i.val false at hEq
    rw [reportPrefix_getD u i.val 9 i.isLt, reportPrefix_getD v i.val 9 i.isLt] at hEq
    exact congrArg (fun b => b && true) hEq.symm

private theorem mixedBasis_self_parity (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9) (u v : Str)
    (h : (wrapConsistency (mixedBasis W axes) true false).acceptsReport u v = true) :
    dotBits (fun i => v.getD i.val false) a = dotBits (fun i => u.getD i.val false) a := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : v.take 9 = u.take 9 := (beq_iff_eq.mp h.2).symm
  have hc (i : Fin 9) : v.getD i.val false = u.getD i.val false :=
    (reportPrefix_getD v i.val 9 i.isLt).symm.trans
      ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD u i.val 9 i.isLt))
  rw [funext hc]

/-- Every full-report parity on coordinates sharing one axis agrees
between the literal pure and mixed measurements. -/
theorem mixedParity_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (W : Axis) (axes : Fin 9 → Axis) (a : Qubits 9) (hMask : ∀ i, a i = true → axes i = W) :
    sourceQuestionError S κ L first prep q (pauliBasisMatrix B W a - mixedParityMatrix B axes a) ≤
      16 * sourceLocalLoss bits ε η + 4 * η := by
  let T := mixedBasis W axes
  let ψ := runLayered prep (zeroState n)
  let ℓ := Question.frameWidth 9
  let δ := sourceLocalLoss bits ε η
  let m := reportMask (w := B.outW.length) a
  let read := parityReport (m.map Fin.val)
  have hLoss (sel : Bool) :
      bornWeight ψ - ((wrapConsistency T sel false).questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    let seed := sampleSourceCoins 0 (fun i => i.elim0)
    let c : SourceTestCoins := { seed with item := 5, pureAxis := W, mixed := axes, consistent := sel, secondMarginal := false }
    exact ⟨c, by change (5 : Fin 6) ≠ 4; decide, rfl⟩
  have hRead (r : Str) : read r = dotBits (fun i => r.getD i.val false) a := reportMask_parity_eq_dot a r hOut
  have hSizes : numInstr (B.nativeParityReflection T.first.code m) + numInstr (B.nativeParityReflection T.second.code m) ≤
      largeParityGateBudget B := by
    have hM : m.length ≤ B.outW.length := by
      unfold m reportMask
      simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
    have h₀ := B.nativeParityReflection_numInstr_le T.first.code m
    have h₁ := B.nativeParityReflection_numInstr_le T.second.code m
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  exact sourceCrossConsistency_of_hiding S κ L first B prep decode T δ η (largeParityGateBudget B) q hFit
    (by change 0 ≤ 3; decide) m m
    (fun u v h => (hRead v).trans ((mixedBasis_self_parity W axes a u v h).trans (hRead u).symm))
    (fun u v h => (hRead v).trans ((mixedBasis_accepted_parity W axes a hMask u v h).trans (hRead u).symm))
    (hLoss true) (hLoss false) hSizes hHide

end QSampVerif.HNTest
