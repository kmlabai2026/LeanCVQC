import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- A literal raw reply selects the current native response while its
measured report coordinate remains available for the original-mask twirl. -/
def nativeMBQCCarriedRound {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) :
    Matrix (W × Qubits n) (W × C) ℂ :=
  (nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)).submatrix
    (fun p => (p.1,p.2,a)) id

/-- The carried round is the actual requested response times the incoming
ciphertext operator on every compatible raw plaintext-coordinate branch. -/
theorem nativeMBQCCarriedRound_apply {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (b : W) (y : Qubits n) (p : W × C) :
    nativeMBQCCarriedRound s cap msg physical K a (b,y) p =
      if nativeMBQCReportCopy s cap y = (b,y,a) then (s.responseMatrix msg * K) y p else 0 := by
  unfold nativeMBQCCarriedRound
  simp only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,nativeMBQCMeasuredRound,Matrix.of_apply]
  rw [← physical.sum_comp (fun x => s.responseMatrix msg y x * K x p)]
  by_cases h : nativeMBQCReportCopy s cap y = (b,y,a) <;> simp [h]

/-- Selecting the literal raw report commutes with the measured Pauli
expansion and yields the exact carried operator used at the next stage. -/
theorem nativeMBQCCarriedRound_measuredPauliCoeff {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (q : W × W) :
    measuredPauliCoeff (nativeMBQCCarriedRound s cap msg physical K a) q =
      nativeMBQCPauliRawBranch s cap msg physical K q a := by
  rfl

/-- For a real horizontal measurement, the original pad average with
arbitrary distinct incoming cross-term operators is exactly the factored
updated-key density at each actual raw reply. -/
theorem nativeMBQCCarriedRound_teleportation_cross {n : ℕ} {A R : Type*} [Fintype A]
    [Fintype R] [DecidableEq R] (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (ψ φ : W × (Bool × R) → ℂ) (x : ZMod 2) (t : ZMod 8) (otherPad : Matrix R R ℂ) (pass : W → Bool) :
    let M := nativeMBQCCarriedRound s cap msg physical K a
    let N := nativeMBQCCarriedRound s cap msg physical L a
    let oldPad (d : W) := (1 : Matrix W W ℂ) ⊗ₖ (survivingPadBeforeFeedback x (d 0) t ⊗ₖ otherPad)
    let raw D d p := retainedPaddedBranch D d p * oldPad d
    let P := padXT x t ⊗ₖ otherPad
    let u (q : W × W) := decodedCopyVector pass (teleportCopyBranch q ψ)
    let v (q : W × W) := decodedCopyVector pass (teleportCopyBranch q φ)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : W × W, (nativeMBQCPauliRawBranch s cap msg physical K q a * P) *
        traceExtracted (Matrix.vecMulVec (u q) (star (v q))) *
        (nativeMBQCPauliRawBranch s cap msg physical L q a * P)ᴴ := by
  have h := teleportation_retainedReport_copyRecord_cross
    (nativeMBQCCarriedRound s cap msg physical K a) (nativeMBQCCarriedRound s cap msg physical L a)
    ψ φ x t otherPad pass
  dsimp only at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [← traceExtracted_decodedCopyVector_apply_cross]
  rfl

/-- The trap case preserves both arbitrary incoming cross-term operators
and the same physical raw response, while projecting the private record
against the verifier's check. -/
theorem nativeMBQCCarriedRound_trap_cross {n : ℕ} {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (P : Matrix C C ℂ)
    (ψ φ : W × C → ℂ) (pass : W → Bool) :
    let M := nativeMBQCCarriedRound s cap msg physical K a
    let N := nativeMBQCCarriedRound s cap msg physical L a
    let raw D d p := retainedPaddedBranch D d p * ((1 : Matrix W W ℂ) ⊗ₖ P)
    let u (q : W × W) := decodedCopyVector pass (TrapCopy.trapDecodedPauliBranch q ψ)
    let v (q : W × W) := decodedCopyVector pass (TrapCopy.trapDecodedPauliBranch q φ)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : W × W, (nativeMBQCPauliRawBranch s cap msg physical K q a * P) *
        traceExtracted (Matrix.vecMulVec (u q) (star (v q))) *
        (nativeMBQCPauliRawBranch s cap msg physical L q a * P)ᴴ := by
  exact TrapCopy.trap_retainedReport_copyRecord_cross _ _ P ψ φ pass

end

end QSampVerif.NativeFixedTranscript
