import Theorems.Lem_QSampVerif_Section11HonestInitialization

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms Distillation
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Block (v : ℕ) := 3 * 7 ^ v

/-- The zero root used by the original tree is the single-block trap encoding
of the logical zero used by the authenticated gate identities. -/
theorem trapZeroAmplitudes_eq_encodeWithTraps (v : ℕ) (x : Word (Block v)) :
    trapZeroAmplitudes v x =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)
        (x ∘ finProdFinEquiv) () := by
  classical
  have hTrap : TrapCode.zeroTraps (x ∘ finProdFinEquiv) ↔ trapBlock x 1 = 0 := by
    exact ⟨fun h => funext h, fun h => congrFun h⟩
  unfold trapZeroAmplitudes TrapCode.encodeWithTraps
  have hData : TrapCode.dataPart (x ∘ finProdFinEquiv) = trapBlock x 0 := rfl
  have hPlus : TrapCode.plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [TrapCode.plusTrapScale, plusTrapAmplitude]
  rw [hData, hPlus]
  by_cases h : trapBlock x 1 = 0
  · rw [if_pos h, if_pos (hTrap.mpr h)]
    simp [mul_comm]
  · rw [if_neg h, if_neg (hTrap.not.mpr h)]
    simp

/-- The concrete trap encoding embedding before the final Pauli pad. -/
noncomputable def trapBlockEncodingMatrix (v : ℕ) (π : Equiv.Perm (Fin (Block v))) :
    Matrix (Word (Block v)) Bool ℂ :=
  Matrix.of fun x b => TrapCode.encodeWithTraps v (fun a (_ : Unit) => if a = b then 1 else 0)
    ((trapUnpermute π x) ∘ finProdFinEquiv) ()

theorem trapBlockEncodingMatrix_apply (v : ℕ) (π : Equiv.Perm (Fin (Block v))) (ψ : Bool → ℂ)
    (x : Word (Block v)) :
    (trapBlockEncodingMatrix v π *ᵥ ψ) x =
      TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) ((trapUnpermute π x) ∘ finProdFinEquiv) () := by
  classical
  unfold trapBlockEncodingMatrix
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, TrapCode.encodeWithTraps, Fintype.sum_bool]
  split
  · simp
    ring
  · simp

theorem trapBlockEncodingMatrix_preserves_weight (v : ℕ) (π : Equiv.Perm (Fin (Block v))) (ψ : Bool → ℂ) :
    (∑ x, ‖(trapBlockEncodingMatrix v π *ᵥ ψ) x‖ ^ 2) = ∑ b, ‖ψ b‖ ^ 2 := by
  let chart : Word (Block v) ≃ TrapCode.Block (Fin (7^v)) :=
    (trapUnpermute π).toEquiv.trans (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _))
  simp only [trapBlockEncodingMatrix_apply]
  let f := fun x : TrapCode.Block (Fin (7^v)) =>
    ‖TrapCode.encodeWithTraps v (fun b (_ : Unit) => ψ b) x ()‖ ^ 2
  change (∑ x, f (chart x)) = _
  rw [Equiv.sum_comp]
  exact TrapCode.encodeWithTraps_preserves_weight v (fun b (_ : Unit) => ψ b) ()

theorem trapBlockEncodingMatrix_isometry (v : ℕ) (π : Equiv.Perm (Fin (Block v))) :
    (trapBlockEncodingMatrix v π)ᴴ * trapBlockEncodingMatrix v π = 1 := by
  let E := trapBlockEncodingMatrix v π
  let L := Matrix.toEuclideanLin E
  let I : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] EuclideanSpace ℂ (Word (Block v)) :=
    { toLinearMap := L
      norm_map' := fun x => by
        apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact trapBlockEncodingMatrix_preserves_weight v π x.ofLp }
  have h := I.adjoint_comp_self'
  change L.adjoint ∘ₗ L = LinearMap.id at h
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint E] at h
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  have hx := congrArg (fun f : EuclideanSpace ℂ Bool →ₗ[ℂ] EuclideanSpace ℂ Bool =>
    (f (WithLp.toLp 2 x)).ofLp) h
  exact hx

theorem trapBlockEncodingMatrix_zero (v : ℕ) (π : Equiv.Perm (Fin (Block v))) (x : Word (Block v)) :
    trapBlockEncodingMatrix v π x false = trapZeroPlaintextAmplitudes v π x := by
  have h := trapZeroAmplitudes_eq_encodeWithTraps v (trapUnpermute π x)
  rw [trapZeroPlaintextAmplitudes, Function.comp_apply, h]
  unfold trapBlockEncodingMatrix
  congr 1

/-- The full logical register can be embedded into the same physical row chart
used by the preparation and pad transport theorems. -/
theorem selectedTrapEncoding_isometry {v rows physical : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (Block v))) :
    let Enc := (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v π)).submatrix (trapBankRowChart locate) id
    Encᴴ * Enc = 1 := by
  let E := trapBlockEncodingMatrix v π
  let C := rowTensor (fun _ : Fin rows => E)
  have hAdj : Cᴴ = rowTensor (fun _ : Fin rows => Eᴴ) := by
    ext u y
    simp [C, rowTensor, Matrix.conjTranspose_apply, star_prod]
  have hIsometry : Cᴴ * C = 1 := by
    rw [hAdj]
    change rowTensor (fun _ : Fin rows => Eᴴ) * rowTensor (fun _ : Fin rows => E) = 1
    rw [rowTensor_mul]
    simp only [E, trapBlockEncodingMatrix_isometry, rowTensor_one]
  change (C.submatrix (trapBankRowChart locate) id)ᴴ * C.submatrix (trapBankRowChart locate) id = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hIsometry]
  rfl

/-- The selected physical initialization is the tensor trap-code encoding of
the exact all-zero logical input, including the assigned work registers. -/
theorem selectedTrapZeroInput_encoded {v rows physical : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (Block v))) :
    selectedTrapZeroInput locate π =
      (rowTensor (fun _ : Fin rows => trapBlockEncodingMatrix v π) *ᵥ zeroState rows) ∘
        trapBankRowChart locate := by
  funext x
  change (∏ i, trapZeroPlaintextAmplitudes v π (trapBankRowChart locate x i)) =
      ∑ y : Qubits rows, (∏ i, trapBlockEncodingMatrix v π (trapBankRowChart locate x i) (y i)) *
        (if y = (fun _ => false) then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    trapBlockEncodingMatrix_zero]

theorem selectedTrapZeroInput_normalized {v rows physical : ℕ}
    (locate : Fin rows × Fin (Block v) ≃ Fin physical) (π : Equiv.Perm (Fin (Block v))) :
    (∑ x, ‖selectedTrapZeroInput locate π x‖ ^ 2) = 1 := by
  let f := fun x : Fin rows → Word (Block v) => ‖∏ i, trapZeroPlaintextAmplitudes v π (x i)‖ ^ 2
  change (∑ x, f (trapBankRowChart locate x)) = _
  rw [Equiv.sum_comp]
  simp only [f, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin rows) (x : Word (Block v)) =>
    ‖trapZeroPlaintextAmplitudes v π x‖ ^ 2)]
  have h : (∑ x, ‖trapZeroPlaintextAmplitudes v π x‖ ^ 2) = 1 := trapZeroPlaintext_normalized v π
  simp [h]

end QSampVerif
