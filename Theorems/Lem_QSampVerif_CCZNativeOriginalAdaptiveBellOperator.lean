import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuter
import Theorems.Lem_QSampVerif_NativePacketPauliPathHistory

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The original complete Bell response fields at their own clock,
keeping all prover response bits and corresponding public messages. -/
noncomputable def originalDecoderAdaptiveFields (v : ℕ) {n : ℕ}
    (cap : ℕ) (bell : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (h : NativePacketPauliHistory (fun _ => Width v) bell 11) : NativePacketPathFields n :=
  let path := nativePacketHistoryReadPath (fun _ => Width v) bell next initial h
    (fun _ _ => originalDecoderBellSelector v cap) (fun _ => ∅)
  ⟨path.step,path.msg,path.raw⟩

/-- The Fourier labels in the same original adaptive Bell replies. -/
noncomputable def originalDecoderAdaptivePauliTape (v : ℕ) {n : ℕ} (bell : ℕ → RoundStep n)
    (h : NativePacketPauliHistory (fun _ => Width v) bell 11) : OriginalDecoderPauliTape v :=
  futureUseMasksEquiv (fun _ => Width v) 0 11 (fun j => (nativePacketHistoryCut (fun _ => Width v) bell h (0+j.val)).2)

/-- The fixed ciphertext operator of a strict original Bell refinement
is the adaptive direct operator at the same fixed complete history. -/
theorem originalDecoderDirectOuter_adaptive {v n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (cap : ℕ) (bell : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (h : NativePacketPauliHistory (fun _ => Width v) bell 11)
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v R 0) ℂ) :
    let m : ℕ → ℕ := fun _ => Width v
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let W := originalDecoderPrepareAt v R (Equiv.refl _)
    let A := originalDecoderFinalBasis v R
    originalDecoderDirectOuter cap (originalDecoderAdaptiveFields v cap bell next initial h) π b
      (originalDecoderAdaptivePauliTape v bell h) G =
      (nativePreparedPacketDirectHistoryOperator m bell select next initial (fun j _ => W j) G 11 h).submatrix id A.symm := by
  intro m select W A
  let path := nativePacketHistoryReadPath m bell next initial h select (fun _ => ∅)
  let fields := originalDecoderAdaptiveFields v cap bell next initial h
  let tape := originalDecoderAdaptivePauliTape v bell h
  let actual := originalDecoderLiteralReadPath cap fields π b
  let prepared := nativePreparedPacketDirectHistoryOperator m bell select next initial (fun j _ => W j) G 11 h
  have hPath : actual.fixedDirectPauliOperator W 0 11 tape G = path.fixedDirectPauliOperator W 0 11 tape G := by
    unfold actual originalDecoderLiteralReadPath
    exact fixedDirectReadPath_guard_irrel (m := m) fields (fun _ => originalDecoderBellSelector v cap) _ _ W 0 11 tape G
  have hHistory := nativePacketHistoryReadPath_directOperator m bell next initial select (fun _ => ∅)
    (fun j _ => W j) G 11 h
  dsimp only at hHistory
  have hEnd : path.fixedDirectPauliOperator W 0 11 tape G = prepared := by
    change path.fixedDirectPauliOperator W 0 11 tape G = prepared.submatrix id (Equiv.refl _)
    exact hHistory
  change (actual.fixedDirectPauliOperator W 0 11 tape G).submatrix id A.symm = prepared.submatrix id A.symm
  rw [hPath,hEnd]
  rfl

end QSampVerif.TriorthogonalCCZ
