import Theorems.Lem_QSampVerif_NativePacketPauliRefinement

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Classical Matrix Kronecker

private abbrev Word (m : ℕ) := NativeMeasuredWord m

private theorem measuredPauliCoeff_rightReference {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (T : Matrix A A ℂ) (q : Word m × Word m) :
    measuredPauliCoeff (M * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ T)) q = measuredPauliCoeff M q * T := by
  have hM (y x : Word m) (b : B) (a : A) :
      (M * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ T)) (y,b) (x,a) = ∑ u, M (y,b) (x,u) * T u a := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [if_true,one_mul]
    · intro u _ hu
      simp only [hu,if_false,zero_mul,mul_zero,Finset.sum_const_zero]
    · simp
  ext b a
  simp only [measuredPauliCoeff,Matrix.of_apply,hM,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro x _
  ac_rfl

/-- A matrix on the carried reference of a single native Pauli group
passes through the exact complete-raw ciphertext operator. -/
theorem nativePacketResponsePauli_rightReference {n m : ℕ} {A : Type*} [Fintype A]
    (step : RoundStep n) (select : Qubits step.outW.length → Word m) (msg : Str)
    (raw : Qubits step.outW.length) (q : Word m × Word m)
    (G : Matrix (Qubits n) (Word m × A) ℂ) (T : Matrix A A ℂ) :
    nativePacketResponsePauli step select msg (G * ((1 : Matrix (Word m) (Word m) ℂ) ⊗ₖ T)) raw q =
      nativePacketResponsePauli step select msg G raw q * T := by
  unfold nativePacketResponsePauli
  rw [← Matrix.mul_assoc,measuredPauliCoeff_rightReference]
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]

/-- Carry a spectator operator through a complete native raw and Pauli
history when each original clear chart leaves that spectator in place. -/
theorem NativePacketReadPath.fixedDirectPauliOperator_rightReference {n : ℕ}
    {C : ℕ → Type*} [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (Word (m k) × C (k+1)) (C k) ℂ)
    (T : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (passes : ∀ j, k ≤ j → j < k+h →
      T j * (W j)ᴴ = (W j)ᴴ * ((1 : Matrix (Word (m j)) (Word (m j)) ℂ) ⊗ₖ T (j+1)))
    (q : FutureUseMasks m k h) (G : Matrix (Qubits n) (C k) ℂ) :
    R.fixedDirectPauliOperator W k h q (G * T k) =
      R.fixedDirectPauliOperator W k h q G * T (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [NativePacketReadPath.fixedDirectPauliOperator]
    rw [Matrix.mul_assoc,passes k le_rfl (by omega),← Matrix.mul_assoc,nativePacketResponsePauli_rightReference]
    exact ih (k+1) (fun j h₁ h₂ => passes j (by omega) (by omega)) q.2 _

end QSampVerif.NativeFixedTranscript
