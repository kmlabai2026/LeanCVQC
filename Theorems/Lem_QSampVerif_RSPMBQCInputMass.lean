import Theorems.Lem_QSampVerif_RSPCompactMBQCHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- Fresh zero workspaces preserve the incoming Born mass. -/
theorem appendZeroState_bornWeight {m : ℕ} (ψ : QState m) (q : ℕ) :
    bornWeight (appendZeroState ψ q) = bornWeight ψ := by
  let split : Qubits (m+q) ≃ Qubits m × Qubits q :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let f (v : Qubits m × Qubits q) := ‖ψ v.1‖ ^ 2 * ‖zeroState q v.2‖ ^ 2
  have hTerm (x : Qubits (m+q)) : ‖appendZeroState ψ q x‖ ^ 2 = f (split x) := by
    change ‖ψ (x ∘ Fin.castAdd q) * zeroState q (x ∘ Fin.natAdd m)‖ ^ 2 = _
    rw [norm_mul,mul_pow]
    rfl
  unfold bornWeight
  simp only [hTerm]
  rw [split.sum_comp f,Fintype.sum_prod_type]
  simp only [f,← Finset.mul_sum,show (∑ x : Qubits q, ‖zeroState q x‖ ^ 2) = 1 from bornWeight_zeroState q,mul_one]

set_option maxHeartbeats 500000 in
/-- The verifier's keyed active input is a normalized ideal product
in the original retained computation order. -/
theorem rspMBQCPaddedInput_bornWeight {r : ℕ} [NeZero r] (log : RSPAttemptLog)
    (hKeep : r*r ≤ log.retained.length) {m : ℕ} (hM : m ≤ r*r) (keys : Str) :
    bornWeight (rspMBQCPaddedInput log m keys) = 1 := by
  let φ := rspIdealRoutedComputationPrefix log hKeep hM
  let ψ := rspMBQCPaddedInput log m keys
  let entry (i : Fin m) := keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))
  let amp (i : Fin m) := sourceTagAmplitude ((entry i).axes 0,(entry i).label 0)
  have hφ : bornWeight φ = 1 := bornWeight_qubit_product amp
    (fun i => sourceTagAmplitude_bornWeight ((entry i).axes 0) ((entry i).label 0))
  have hTrace (u : QState m) : (Matrix.vecMulVec u (star u)).trace.re = bornWeight u := by
    simp only [Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,Pi.star_apply,Complex.re_sum,bornWeight]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hEq := congrArg (fun D : Matrix (Qubits m) (Qubits m) ℂ => D.trace.re)
    (rspIdealRoutedComputationPrefix_keyed log hKeep hM keys)
  change (Matrix.vecMulVec φ (star φ)).trace.re = (Matrix.vecMulVec ψ (star ψ)).trace.re at hEq
  rw [hTrace,hTrace] at hEq
  exact hEq.symm.trans hφ

end

end QSampVerif.HNTest.NativeMeasurement
