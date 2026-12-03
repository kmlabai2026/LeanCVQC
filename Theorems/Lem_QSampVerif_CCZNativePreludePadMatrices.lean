import Theorems.Lem_QSampVerif_CCZNativeLoadedPadMatrices
import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem registerPadMatrix_mulVec {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (φ : RegisterBasis v n → ℂ) (x : RegisterBasis v n) :
    (packetBankPadMatrix π k *ᵥ φ) x = applyRegisterPads π k (fun a (_ : Unit) => φ a) x () := by
  simp only [packetBankPadMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- Exact original pad propagation through a native transversal prelude
CNOT, for every input amplitude and without any codespace constraint. -/
theorem nativeCNOTAt_padMatrix_transport {v n : ℕ} (s : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) :
    nativeCNOTAtMatrix s * packetBankPadMatrix π k =
      packetBankPadMatrix π (registerCNOTKeys s k) * nativeCNOTAtMatrix s := by
  apply Matrix.mulVec_injective
  funext φ x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [registerPadMatrix_mulVec]
  have h : (packetBankPadMatrix π k *ᵥ φ) =
      fun a => applyRegisterPads π k (fun b (_ : Unit) => φ b) a () := by
    funext a
    exact registerPadMatrix_mulVec π k φ a
  rw [h]
  have hC (a : RegisterBasis v n) : (nativeCNOTAtMatrix s *ᵥ φ) a =
      physicalCNOTAt s (fun b (_ : Unit) => φ b) a () :=
    nativeCNOTAtMatrix_apply s (fun b (_ : Unit) => φ b) a ()
  simp_rw [hC]
  exact (nativeCNOTAtMatrix_apply s (applyRegisterPads π k (fun b (_ : Unit) => φ b)) x ()).trans
    (physicalCNOTAt_applyRegisterPads s π k (fun b (_ : Unit) => φ b) x ())

/-- Pad transport through the transversal prelude CNOT still holds when its
register is entangled with other packets carrying an arbitrary operator. -/
theorem nativeCNOTAt_padMatrix_transport_tensor {A : Type*} [Fintype A] [DecidableEq A] {v n : ℕ}
    (s : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (T : Matrix A A ℂ) :
    (nativeCNOTAtMatrix s ⊗ₖ (1 : Matrix A A ℂ)) * (packetBankPadMatrix π k ⊗ₖ T) =
      (packetBankPadMatrix π (registerCNOTKeys s k) ⊗ₖ T) * (nativeCNOTAtMatrix s ⊗ₖ (1 : Matrix A A ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, nativeCNOTAt_padMatrix_transport]

end QSampVerif.CCZInjection
