import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalPauliMass
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalTerminalRows

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- The ciphertext operator of a fixed original raw and Fourier history
uses the same messages, responses, and placement for every final output. -/
theorem targetNativePauliPath_fixedDirectPauliOperator_output_eq {v lam ambient : ℕ} {C : TargetCircuit}
    {B : ℕ → Type*} [∀ j, Fintype (B j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C)
    (z z' : Qubits C.outW.length) (step : ℕ → RoundStep ambient)
    (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (W : ∀ j, Matrix (Word (targetReadPadWidth v lam C) j × B (j+1)) (B j) ℂ)
    (k h : ℕ) (q : FutureUseMasks (targetReadPadWidth v lam C) k h) (G : Matrix (Qubits ambient) (B k) ℂ) :
    (targetNativePauliPath π cap b z step msg raw).fixedDirectPauliOperator W k h q G =
      (targetNativePauliPath π cap b z' step msg raw).fixedDirectPauliOperator W k h q G := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    rw [NativePacketReadPath.fixedDirectPauliOperator,NativePacketReadPath.fixedDirectPauliOperator]
    exact ih (k+1) q.2 _

/-- The exact original Born expansion written in scalar clear masses,
with the common positive ciphertext operator chosen once for all outputs. -/
theorem targetChronological_bornReplay_plainMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output referenceOutput : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let fixed := targetNativePauliPath_adaptive π cap b referenceOutput P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare Unit hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let raw (j : ℕ) := fixed.select j (fixed.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    let Ω := nativePacketUniformReference (B (physicalReadPathEnd 0 count))
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    ∑ q : FutureUseMasks m 0 count,
      refMass Ω (fixed.fixedDirectPauliOperator W 0 count q G) *
        ∑ y : FutureUseOutcomes m raw accept 0 count,
          nativePlainMass (loadedSuffixPlain m B U raw accept 0 count q y ψ) := by
  intro B m count path fixed E W U pads raw accept Ω
  have h := targetChronological_bornReplay_pauliMass hOut π split tracks cap b output P next start a tr hLen G ψ
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro q _
  have hCipher :
      path.fixedDirectPauliOperator W 0 count q G = fixed.fixedDirectPauliOperator W 0 count q G := by
    let S := NativePacketPathFields.adaptive P next start count a tr
    exact targetNativePauliPath_fixedDirectPauliOperator_output_eq π cap b output referenceOutput
      S.step S.msg S.raw W 0 count q G
  change refMass Ω (path.fixedDirectPauliOperator W 0 count q G) *
       (∑ y : FutureUseOutcomes m raw accept 0 count,
         (amplitudeDensity (loadedSuffixPlain m B U raw accept 0 count q y ψ)).trace.re) = _
  rw [hCipher]
  refine congrArg (refMass Ω (fixed.fixedDirectPauliOperator W 0 count q G) * ·) (Finset.sum_congr rfl ?_)
  intro y _
  exact amplitudeDensity_trace_re_nativePlainMass _

end QSampVerif
