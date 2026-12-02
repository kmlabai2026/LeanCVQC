import Theorems.Lem_QSampVerif_AuthenticatedRegisterCNOT
import Theorems.Lem_QSampVerif_CCZPhysicalBellRound
import Theorems.Lem_QSampVerif_CCZPhysicalDirectRound
import Theorems.Lem_QSampVerif_DistillationOuterSchedule

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2
private abbrev BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem tensorIdentity_isometry {A L : Type*} [Fintype A] [Fintype L]
    [DecidableEq A] [DecidableEq L] (U : Matrix A A ℂ) (h : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix L L ℂ))ᴴ * (U ⊗ₖ (1 : Matrix L L ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- The exact native X/Z basis and computational report relabeling meet the
joint residual budget at a physical packet cut. The prover operation may
act on every live coordinate and its arbitrary private reference. -/
theorem nativeDirectRead_referenceBudget {L S R : Type*}
    [Fintype L] [Fintype S] [Fintype R] [DecidableEq L] [DecidableEq S]
    (v : ℕ) (basis : MeasurementBasis)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (G : Matrix ((Report v × L) × S) ((Report v × L) × S) ℂ)
    (M : Matrix (DirectWord v × (R × (L × S))) (DirectWord v × (L × S)) ℂ)
    (hM : IsKrausContraction M)
    (correction : UseTwirlWordPad v → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let E := (useReportWord v).prodCongr (Equiv.refl L)
    let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix L L ℂ)
    let W := liveTransport (S := S) E U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : UseTwirlWordPad v, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤
      refMass (liveReference (Report v × L) Ω) G := by
  let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix L L ℂ)
  have hU : Uᴴ * U = 1 := tensorIdentity_isometry _ (physicalPacketBasisMatrix_unitary v basis).1
  exact corrected_live_reference_step Ω hΩ ((useReportWord v).prodCongr (Equiv.refl L))
    U hU (mul_eq_one_comm.mp hU) G M hM correction hCorrection

/-- The native Bell CNOTs, physical Pauli history, and X/Z change of basis
also satisfy the joint budget when an entire read group is gathered. -/
theorem nativeBellRead_referenceBudget {L S R : Type*}
    [Fintype L] [Fintype S] [Fintype R] [DecidableEq L] [DecidableEq S]
    (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (G : Matrix (((Fin n → BellRecord v) × L) × S) (((Fin n → BellRecord v) × L) × S) ℂ)
    (M : Matrix (BellWord v n × (R × (L × S))) (BellWord v n × (L × S)) ℂ)
    (hM : IsKrausContraction M)
    (correction : (BellWord v n × BellWord v n) → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let E := (packBellWords v n).prodCongr (Equiv.refl L)
    let U := bellReadMatrix v n e f ⊗ₖ (1 : Matrix L L ℂ)
    let W := liveTransport (S := S) E U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : BellWord v n × BellWord v n, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤
      refMass (liveReference ((Fin n → BellRecord v) × L) Ω) G := by
  let U := bellReadMatrix v n e f ⊗ₖ (1 : Matrix L L ℂ)
  have hU : Uᴴ * U = 1 := tensorIdentity_isometry _ (bellReadMatrix_unitary v n e f).1
  exact corrected_live_reference_step Ω hΩ ((packBellWords v n).prodCongr (Equiv.refl L))
    U hU (mul_eq_one_comm.mp hU) G M hM correction hCorrection

/-- The physical transversal CNOT at the native addressed pair is a basis
permutation even on arbitrary malformed ciphertext. -/
def nativeCNOTAtEquiv {v n : ℕ} (select : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) := by
  let f (a : RegisterBasis v n) := Function.update a (select 1) (a (select 1) + a (select 0))
  have hn : select 0 ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  have h : Function.Involutive f := by
    intro a
    have hx : a (select 0) + a (select 0) = 0 :=
      funext fun j => (by decide : ∀ b : ZMod 2, b + b = 0) (a (select 0) j)
    simp only [f, Function.update_self, Function.update_of_ne hn, Function.update_idem,
      add_assoc, hx, add_zero, Function.update_eq_self]
  exact Function.Involutive.toPerm f h

noncomputable def nativeCNOTAtMatrix {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    Matrix (RegisterBasis v n) (RegisterBasis v n) ℂ :=
  (1 : Matrix (RegisterBasis v n) (RegisterBasis v n) ℂ).submatrix (nativeCNOTAtEquiv select) id

theorem nativeCNOTAtMatrix_apply {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    (nativeCNOTAtMatrix select *ᵥ (ψ · r)) a = physicalCNOTAt select ψ a r := by
  unfold nativeCNOTAtMatrix
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem nativeCNOTAtMatrix_unitary {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    let U := nativeCNOTAtMatrix (v := v) select
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have h : (nativeCNOTAtMatrix (v := v) select)ᴴ * nativeCNOTAtMatrix select = 1 := by
    unfold nativeCNOTAtMatrix
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨h, mul_eq_one_comm.mp h⟩

end QSampVerif.CCZInjection
