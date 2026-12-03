import Theorems.Lem_QSampVerif_NativeQPIPRecordedPadMass
import Theorems.Lem_QSampVerif_CutAndChooseColors

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Put the separate output/private-record coordinates of each copy into
live ciphertext and private-record registers. -/
def factoredRecordedVector {I E W : Type*} [Fintype I] {A : I → Type*}
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) : E × W → ℂ :=
  fun p => ∏ i, (u i).ofLp (coords p i)

theorem bornWeight_factoredRecordedVector {I E W : Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) :
    bornWeight (factoredRecordedVector coords u) = ∏ i, ‖u i‖ ^ 2 := by
  unfold bornWeight factoredRecordedVector
  rw [coords.sum_comp (fun x => ‖∏ i, (u i).ofLp (x i)‖ ^ 2)]
  exact tensorPreparation_normSq u

private theorem bornWeight_factoredRecordedVector_trapGate_le {I E W : Type*}
    [Fintype I] [DecidableEq I] [Fintype E] [Fintype W] {A : I → Type*} [∀ i, Fintype (A i)]
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) (hU : ∀ i, ‖u i‖ ≤ 1)
    (tested : Finset I) (passes : I → Bool → Bool) (colors : I → Bool)
    (hZero : ∀ i ∈ tested, passes i (colors i) = false → u i = 0) :
    bornWeight (factoredRecordedVector coords u) ≤ if ∀ i ∈ tested, passes i (colors i) = true then 1 else 0 := by
  rw [bornWeight_factoredRecordedVector]
  split_ifs with h
  · exact Finset.prod_le_one (fun i _ => sq_nonneg ‖u i‖)
      (fun i _ => by nlinarith [norm_nonneg (u i), hU i])
  · push Not at h
    obtain ⟨i,hi,hBad⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hZero i hi (Bool.eq_false_of_not_eq_true hBad)])]

/-- The literal adaptive continuation cannot increase the contribution of a
high-preparation-fault bank. The bound averages the same real subset and
independent trap colors as the private verifier, and is measured against
the original ciphertext reference. -/
theorem nativeAccepted_preparationBank_le {I E R B O : Type*} {n : ℕ} [Fintype I] [DecidableEq I] [Fintype E]
    [Fintype R] [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
    {A : I → Type*} [∀ i,Fintype (A i)]
    (bank support : Finset I) (size : ℕ) (hBank : bank.card = 2 * size) (hSupport : support ⊆ bank)
    (passes : I → Bool → Bool) (hDetect : ∀ i ∈ support, ∃ d, passes i d = false)
    (P : Prover) (start rounds : ℕ)
    (next : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Str)
    (output : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Option O)
    (history : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript)
    (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (coords : (E × (Fin n → ZMod 2)) ≃ (∀ i, A i))
    (u : Finset I → (I → Bool) → ∀ i, EuclideanSpace ℂ (A i))
    (hU : ∀ real colors i, ‖u real colors i‖ ≤ 1)
    (hZero : ∀ real colors i, i ∈ bank \ real → passes i (colors i) = false → u real colors i = 0)
    (aux : R → ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (real : Finset I) (colors : I → Bool) (x z : W) :=
      place * recordedCiphertextInput (factoredRecordedVector coords (u real colors)) aux K x z * placeᴴ
    let mass (real : Finset I) (colors : I → Bool) := (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next real colors x z) (output real colors x z) start rounds
        (history real colors x z) (ρ real colors x z) o).re
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ refMass Ω K * (3 / 4 : ℝ)^support.card := by
  intro W Ω ρ mass
  have hΩ : Ω.PosSemidef := by
    apply Matrix.PosSemidef.kronecker
    · have h : (0 : ℝ) ≤ 1 / (Fintype.card W : ℝ) := by positivity
      have hc : (1 / (Fintype.card W : ℂ)) = ((1 / (Fintype.card W : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.nonneg_iff.mpr ⟨h,rfl⟩)
    · exact Matrix.posSemidef_vecMulVec_self_star _
  have hRef : 0 ≤ refMass Ω K := (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same K).trace_nonneg).1
  have hOne (real : Finset I) (colors : I → Bool) :
      mass real colors ≤ refMass Ω K * if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0 := by
    apply (nativeAccepted_recordedCiphertext_pad_total_le P (next real colors) (output real colors) start rounds
      (history real colors) place hPlace (factoredRecordedVector coords (u real colors)) aux K).trans
    exact mul_le_mul_of_nonneg_left (bornWeight_factoredRecordedVector_trapGate_le
      coords (u real colors) (hU real colors) (bank \ real) passes colors (hZero real colors)) hRef
  have hColors (real : Finset I) :
      ((2 : ℝ)^Fintype.card I)⁻¹ * (∑ colors : I → Bool, mass real colors) ≤
        refMass Ω K * trapColorsAllPass (bank \ real) passes := by
    unfold trapColorsAllPass
    calc
      _ ≤ ((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool,
          refMass Ω K * (if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun colors _ => hOne real colors) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ ≤ (∑ real ∈ bank.powersetCard size, refMass Ω K * trapColorsAllPass (bank \ real) passes) /
        (bank.powersetCard size).card := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun real _ => hColors real) (by positivity)
    _ = refMass Ω K * ((∑ real ∈ bank.powersetCard size, trapColorsAllPass (bank \ real) passes) /
        (bank.powersetCard size).card) := by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (cutAndChoose_trapColors_accept_le bank support size hBank hSupport passes hDetect) hRef

end

end QSampVerif.NativeFixedTranscript
