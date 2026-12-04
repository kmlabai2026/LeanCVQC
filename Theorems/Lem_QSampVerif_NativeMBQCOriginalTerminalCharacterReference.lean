import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCoherent
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalDensity

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private theorem terminalReference_unitPhase {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : Matrix B A ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    refMass ρ (c • K) = refMass ρ K := by
  have h : star c * c = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  simp only [refMass,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,one_smul]

private theorem terminalReference_unitary {I S O : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O]
    (U : Matrix (I → Bool) (I → Bool) ℂ) (hU : U * Uᴴ = 1)
    (K : Matrix O ((I → Bool) × S) ℂ) (ρ : Matrix S S ℂ) :
    let Ω := (((Fintype.card (I → Bool) : ℂ)⁻¹) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ ρ
    let W := U ⊗ₖ (1 : Matrix S S ℂ)
    refMass Ω (K*W) = refMass Ω K := by
  intro Ω W
  have hKeep : W * Ω * Wᴴ = Ω := by
    simp only [W,Ω,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,hU]
  simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [show W * (Ω * (Wᴴ * Kᴴ)) = (W*Ω*Wᴴ) * Kᴴ by simp only [Matrix.mul_assoc],hKeep]

/-- The entire original terminal source-character bank and its public
phase preserve the reference trace of an arbitrary outer coefficient.
The auxiliary state is allowed to entangle all untouched registers. -/
theorem mbqcOriginalTerminalCharacterGauge_refMass {I S O : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O]
    (f : I → MBQCOriginalKeyCharacter) (τ : I → ZMod 4) (K : Matrix O ((I → Bool) × S) ℂ)
    (ρ : Matrix S S ℂ) :
    let Ω := (((Fintype.card (I → Bool) : ℂ)⁻¹) • (1 : Matrix (I → Bool) (I → Bool) ℂ)) ⊗ₖ ρ
    let Q := mbqcOriginalTerminalCharacterGauge (S := S) f
    let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
    refMass Ω (c • (K*Q)) = refMass Ω K := by
  intro Ω Q c
  have hc : ‖c‖ = 1 := by simp only [c,norm_prod,norm_equatorCharacter,Finset.prod_const_one]
  rw [terminalReference_unitPhase _ _ _ hc]
  let oneRow : (I → Bool) ≃ ((I → Bool) × Unit) :=
    { toFun := fun u => (u,()), invFun := Prod.fst, left_inv := fun _ => rfl,
      right_inv := by rintro ⟨u,⟨⟩⟩; rfl }
  let single := mbqcOriginalTerminalCharacterGauge (S := Unit) f
  let U := single.submatrix oneRow oneRow
  have hU : U * Uᴴ = 1 := by
    have hSingle : single * singleᴴ = 1 :=
      mul_eq_one_comm.mp (mbqcOriginalTerminalCharacterGauge_isometry (S := Unit) f)
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hSingle,Matrix.submatrix_one_equiv]
  have hQ : Q = U ⊗ₖ (1 : Matrix S S ℂ) := by
    ext ⟨u,s⟩ ⟨v,t⟩
    simp only [Q,U,single,mbqcOriginalTerminalCharacterGauge,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,
      oneRow,Equiv.coe_fn_mk,Matrix.one_apply,if_true,mul_one]
  rw [hQ]
  exact terminalReference_unitary U hU K ρ

end

end QSampVerif
