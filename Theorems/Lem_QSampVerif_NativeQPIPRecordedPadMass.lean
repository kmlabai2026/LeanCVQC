import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_FactorizableInputMass

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

private abbrev Plain (n : ℕ) := Fin n → ZMod 2

private def recordedCiphertextVector {n : ℕ} {E R B : Type*} [Fintype R]
    (u : E × Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (Plain n × R) ℂ) (x z : Plain n) (e : E) : B → ℂ :=
  (K * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ (fun p : Plain n × R => u (e,p.1) * aux p.2)

/-- The post-preparation input retains the actual amplitudes of the private
copy records until tracing them, and the subsequent attack may act jointly
on all encrypted outputs and auxiliary memory. -/
def recordedCiphertextInput {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R]
    (u : E × Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (Plain n × R) ℂ) (x z : Plain n) : Matrix B B ℂ :=
  ∑ e, let v := recordedCiphertextVector u aux K x z e
       Matrix.vecMulVec v (star v)

theorem recordedCiphertextInput_positive {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R] [Fintype B]
    (u : E × Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (Plain n × R) ℂ) (x z : Plain n) :
    (recordedCiphertextInput u aux K x z).PosSemidef := by
  unfold recordedCiphertextInput
  apply Matrix.posSemidef_sum
  intro e _
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem trace_dyad_re {B : Type*} [Fintype B] (v : B → ℂ) :
    (Matrix.vecMulVec v (star v)).trace.re = bornWeight v := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re,bornWeight]

/-- Averaging the surviving Pauli keys gives the exact live reference mass
for a joint state with private copy records. Arbitrary dependence of the
plaintext ket on earlier preparation secrets stays in its Born weight. -/
theorem recordedCiphertextInput_pad_average {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R] [Fintype B]
    (u : E × Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (Plain n × R) ℂ) :
    let W := Plain n
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, (recordedCiphertextInput u aux K x z).trace.re =
      refMass Ω K * bornWeight u := by
  intro W Ω
  let f (x z : W) (e : E) : ℝ := bornWeight (recordedCiphertextVector u aux K x z e)
  have hTrace (x z : W) : (recordedCiphertextInput u aux K x z).trace.re = ∑ e, f x z e := by
    simp only [recordedCiphertextInput, Matrix.trace_sum, Complex.re_sum, trace_dyad_re, f]
  have hSum : (∑ x, ∑ z, ∑ e, f x z e) = ∑ e, ∑ x, ∑ z, f x z e := by
    calc
      _ = ∑ x, ∑ e, ∑ z, f x z e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hBorn : bornWeight u = ∑ e : E, bornWeight (fun p : W => u (e,p)) :=
    Fintype.sum_prod_type (fun p => ‖u p‖ ^ 2)
  rw [show (∑ x : W, ∑ z : W, (recordedCiphertextInput u aux K x z).trace.re) = ∑ e, ∑ x, ∑ z, f x z e by
    simp only [hTrace, hSum], hBorn, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [f, recordedCiphertextVector, bornWeight] using
    factorizableInputMass_pad_average (fun p => u (e,p)) aux K

/-- The actual accepted adaptive suffix, including policies that depend on
the secret surviving Pauli keys, uses at most the post-preparation live
mass after the same private key average. -/
theorem nativeAccepted_recordedCiphertext_pad_total_le {n : ℕ} {O E R B : Type*}
    [Fintype O] [DecidableEq O] [Fintype E] [Fintype R] [Fintype B] [DecidableEq B]
    (P : Prover) (next : Plain n → Plain n → Transcript → Str)
    (output : Plain n → Plain n → Transcript → Option O) (start rounds : ℕ)
    (history : Plain n → Plain n → Transcript) (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (u : E × Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (Plain n × R) ℂ) :
    let W := Plain n
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (x z : W) := place * recordedCiphertextInput u aux K x z * placeᴴ
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next x z) (output x z) start rounds (history x z) (ρ x z) o).re ≤
      refMass Ω K * bornWeight u := by
  dsimp only
  rw [← recordedCiphertextInput_pad_average u aux K]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro z _
  let σ := recordedCiphertextInput u aux K x z
  have hσ : σ.PosSemidef := recordedCiphertextInput_positive u aux K x z
  have hρ : (place * σ * placeᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same place
  have hTrace : (place * σ * placeᴴ).trace.re = σ.trace.re := by
    rw [Matrix.trace_mul_cycle, hPlace, Matrix.one_mul]
  exact (nativeAcceptedOutput_total_le P _ _ start rounds (history x z) _ hρ).trans_eq hTrace

end

end QSampVerif.NativeFixedTranscript
