import Theorems.Lem_QSampVerif_CCZNativeOriginalDoubleRetiredColumn
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev W (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private def decoderRetainedMapRef {v : ℕ} {R S : Type*} (e : R → S)
    (x : OriginalDecoderPadReference v R) : OriginalDecoderPadReference v S :=
  (x.1,x.2.1,e x.2.2)

private theorem originalDecoderEncodedLogicalInput_factorReference {v : ℕ} {R S : Type*}
    (e : R → S) (c : R → ℂ) (ψ : Qubits 42 → S → ℂ)
    (b : Fin 11 → BellLabel) (x : OriginalDecoderPadReference v R) :
    originalDecoderEncodedLogicalInput (fun a r => ψ a (e r)*c r) b x =
      originalDecoderEncodedLogicalInput ψ b (decoderRetainedMapRef e x) * c x.2.2 := by
  unfold originalDecoderEncodedLogicalInput focusSelectedRegister decoderRetainedMapRef
  simp only [← mul_assoc,← Finset.sum_mul]
  ring

/-- The exact reconstructed original Bell bank acts on its own old
data and fresh supply. An arbitrary multiplier on the untouched
reference passes through each reconstructed row. -/
theorem originalDecoderReconstructedRows_factorReference {v : ℕ} {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (e : R → S) (η : S → ℂ) (c : R → ℂ)
    (b : Fin 11 → BellRecord v) (x : OriginalDecoderPadReference v R) :
    originalDecoderReconstructedRows π bad syn (fun r => η (e r)*c r) b x =
      originalDecoderReconstructedRows π bad syn η b (decoderRetainedMapRef e x) * c x.2.2 := by
  rw [originalDecoderReconstructedRows_formula,originalDecoderReconstructedRows_formula]
  dsimp only
  have hD : decodedPhaseInput (fun r => η (e r)*c r) =
      fun a r => decodedPhaseInput η a (e r)*c r :=
    funext fun a => funext fun r => decodedPhaseInput_factorReference e η c a r
  rw [hD]
  rw [originalDecoderRetainedPauli_apply,originalDecoderRetainedPauli_apply]
  simp only [bellPairBankDataFault,encodeBellPairs,decoderRetainedMapRef,
    originalDecoderEncodedLogicalInput_factorReference,← mul_assoc,← Finset.sum_mul]

/-- The actual accepted decoder clear outcome preserves the same
arbitrary untouched reference multiplier, for each exact decoded
history and Fourier tape. -/
theorem originalDecoderLiteralClearRow_factorReference {v ambient : ℕ} {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → W v × W v)
    (e : R → S) (c : R → ℂ) (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v S → ℂ) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let raw i := path.select i (path.raw i)
    let test (i : ℕ) (_ : W v) := path.accept i
    ∀ (y : FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11) (x : OriginalDecoderPadReference v R),
      originalDecoderLiteralClearRow π cap F decoded q (fun w r => φ w (decoderRetainedMapRef e r)*c r.2.2) y x =
        originalDecoderLiteralClearRow π cap F decoded q φ y (decoderRetainedMapRef e x) * c x.2.2 := by
  intro path raw test y x
  simp only [originalDecoderLiteralClearRow,measureRawPairs,← mul_assoc,← Finset.sum_mul]

/-- A literal accepted reconstructed decoder row is a product of its
local row on the actual decoded packets and its carried passive state. -/
theorem originalDecoderReconstructedLiteralClearRow_tensor {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let raw i := path.select i (path.raw i)
    let test (i : ℕ) (_ : W v) := path.accept i
    ∀ (y : FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11) (x : OriginalDecoderPadReference v R),
      originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
          (originalDecoderReconstructedRows π bad syn η) y x =
        originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
          (originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)) y (x.1,x.2.1,()) * η x.2.2 := by
  intro path raw test y x
  let ψ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  have h : originalDecoderReconstructedRows π bad syn η =
      fun w r => ψ w (decoderRetainedMapRef (fun _ : R => ()) r) * η r.2.2 := by
    funext w r
    simpa only [one_mul,ψ] using
      originalDecoderReconstructedRows_factorReference π bad syn (fun _ : R => ()) (fun _ : Unit => 1) η w r
  rw [h]
  exact originalDecoderLiteralClearRow_factorReference π cap F decoded (originalDecoderAbsolutePauliTape d)
    (fun _ : R => ()) η ψ y x

end QSampVerif.TriorthogonalCCZ
