import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory
import Theorems.Lem_QSampVerif_SourceFourierBudget
import Theorems.Lem_QSampVerif_HNNativeSourceChronology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeLabel
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev PlainBits (remaining : ℕ) := Fin remaining → ZMod 2

private theorem uniformReference_positive {A R : Type*} [Fintype A] [Fintype R]
    (aux : Matrix R R ℂ) (hAux : aux.PosSemidef) : (nativeMeasuredUniformReference (A := A) aux).PosSemidef := by
  unfold nativeMeasuredUniformReference
  apply Matrix.PosSemidef.kronecker _ hAux
  have hn : (0 : ℝ) ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
  have hc :  (Fintype.card A : ℂ)⁻¹ = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc]
  exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.nonneg_iff.mpr ⟨hn,rfl⟩)

private theorem uniformReference_trace {A R : Type*} [Fintype A] [Nonempty A] [Fintype R]
    (aux : Matrix R R ℂ) (hAux : aux.trace.re = 1) : (nativeMeasuredUniformReference (A := A) aux).trace.re = 1 := by
  rw [nativeMeasuredUniformReference,Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul,hAux]

/-- The exact adaptive raw and Pauli refinements do not increase the
Fourier square-root reference budget of the preceding source instrument.
Each previous source record starts the same literal prover at its own
actual raw transcript. -/
theorem nativeMBQCPauliHistory_fourier_sqrt_budget {n : ℕ} {A R G S : Type*}
    [Fintype A] [Fintype R] [AddCommGroup G] [Fintype G] [Fintype S]
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : S → Transcript)
    (physical : ℕ → W × A ≃ Qubits n) (limit : ℕ)
    (aux : Matrix R R ℂ) (hAux : aux.PosSemidef) (hTrace : aux.trace.re = 1)
    (K : S → G → Matrix (Qubits n) (PlainBits limit × R) ℂ)
    (hK : ∀ g, (∑ s, (K s g)ᴴ * K s g) ≤ 1)
    (k : ℕ) (hk : k ≤ limit) :
    let D i := PlainBits (limit-i) × R
    let Ω (i : ℕ) := nativeMeasuredUniformReference (A := PlainBits (limit-i)) aux
    let Aₖ (s : S) (χ : AddChar G ℂ) := nativeMBQCPauliHistoryOperator step cap next (history s) physical
      D (nativeMeasuredPlainChart limit) (instrumentFourierCoeff (K s) χ) k hk
    (∑ χ : AddChar G ℂ, Real.sqrt (∑ s, ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k) (Aₖ s χ h))) ≤
      Real.sqrt (Fintype.card G : ℝ) := by
  intro D Ω Aₖ
  have hRef (s : S) (χ : AddChar G ℂ) :
      (∑ h : NativeMBQCPauliHistory step k, refMass (Ω k) (Aₖ s χ h)) =
        refMass (nativeMeasuredUniformReference aux) (instrumentFourierCoeff (K s) χ) :=
    nativeMBQCPauliHistory_uniformReference step cap next (history s) physical limit
      (instrumentFourierCoeff (K s) χ) aux k hk
  simp only [hRef]
  exact instrumentFourier_sqrt_budget _ (uniformReference_positive aux hAux) (uniformReference_trace aux hTrace) K hK

/-- The accepted physical source packets supply the reference budget for
the adaptive MBQC history expansion. Every chronological source record
keeps its actual raw history and filter before the first measured copy
round. -/
theorem nativeSourceChronology_MBQC_fourier_sqrt_budget {n : ℕ} {A R G : Type*}
    [Fintype A] [Fintype R] [AddCommGroup G] [Fintype G]
    (S : QFHEScheme) (κ L : ℕ) (first sourceReply : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : G → (i : ℕ) → NativeSourceHistory S κ L first i → NativeSourceChoice) (calls : ℕ)
    (accepted : G → NativeSourceHistory S κ L first calls → Bool)
    (step : ℕ → RoundStep (nativeSourceWidth n calls)) (cap : ℕ) (next : Transcript → Str)
    (history : NativeSourceHistory S κ L first calls → Transcript)
    (physical : ℕ → W × A ≃ Qubits (nativeSourceWidth n calls)) (limit : ℕ)
    (input : (PlainBits limit × R) ≃ Qubits n)
    (aux : Matrix R R ℂ) (hAux : aux.PosSemidef) (hTrace : aux.trace.re = 1)
    (k : ℕ) (hk : k ≤ limit) :
    let K (s : NativeSourceHistory S κ L first calls) (g : G) :=
      (((nativeSourceChronology S κ L first sourceReply (choose g) calls).filter (accepted g)).op s).submatrix id input
    let D i := PlainBits (limit-i) × R
    let Ω (i : ℕ) := nativeMeasuredUniformReference (A := PlainBits (limit-i)) aux
    let Aₖ (s : NativeSourceHistory S κ L first calls) (χ : AddChar G ℂ) :=
      nativeMBQCPauliHistoryOperator step cap next (history s) physical D (nativeMeasuredPlainChart limit)
        (instrumentFourierCoeff (K s) χ) k hk
    (∑ χ : AddChar G ℂ, Real.sqrt (∑ s, ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k) (Aₖ s χ h))) ≤
      Real.sqrt (Fintype.card G : ℝ) := by
  intro K D Ω Aₖ
  apply nativeMBQCPauliHistory_fourier_sqrt_budget step cap next history physical limit aux hAux hTrace K _ k hk
  intro g
  let J := (nativeSourceChronology S κ L first sourceReply (choose g) calls).filter (accepted g)
  let gram := ∑ s, (J.op s)ᴴ * J.op s
  have hG (s : NativeSourceHistory S κ L first calls) : (K s g)ᴴ * K s g =
      ((J.op s)ᴴ * J.op s).submatrix input input := by
    dsimp only [K,J]
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  have hSum : (∑ s, ((J.op s)ᴴ * J.op s).submatrix input input) = gram.submatrix input input := by
    ext a b
    simp only [gram,Matrix.submatrix_apply,Matrix.sum_apply]
  simp only [hG,hSum]
  have hPos : ((1 : Matrix (Qubits n) (Qubits n) ℂ)-gram).PosSemidef := Matrix.le_iff.mp J.gram_le
  have hSub := hPos.submatrix input
  have hMatrix : (((1 : Matrix (Qubits n) (Qubits n) ℂ)-gram).submatrix input input) = 1 - gram.submatrix input input := by
    simp only [Matrix.submatrix_sub,Pi.sub_apply,Matrix.submatrix_one_equiv]
  rw [hMatrix] at hSub
  exact Matrix.le_iff.mpr hSub

end

end QSampVerif.NativeFixedTranscript
