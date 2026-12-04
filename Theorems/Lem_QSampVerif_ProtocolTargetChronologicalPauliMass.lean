import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalResidualMass
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalReference

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

private theorem targetChronologicalPhysicalEnd (lam : ℕ) (C : TargetCircuit) :
    physicalReadPathEnd 0 (targetReadRounds lam C).length = End lam C := by
  rw [physicalReadPathEnd_eq_add,Nat.zero_add,targetReadRounds_length_eq,targetTerminalWires_length]

private theorem amplitudeDensity_trace_re_born {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace.re = bornWeight ξ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem targetChronologicalResidual_rowMass_at {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) {j : ℕ} (hj : j = End lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks j) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks j → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks j
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s j
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        (amplitudeDensity (G *ᵥ (pad s *ᵥ ψ))).trace.re) =
    (amplitudeDensity ψ).trace.re * refMass (nativePacketUniformReference B) G := by
  subst j
  simpa only [amplitudeDensity_trace_re_born] using targetChronologicalResidual_rowMass hOut π split tracks G ψ

/-- The accepted original Born mass on a complete native target trace
has one physical reference factor for each Pauli history. Summing the
compatible clear rows supplies its remaining scalar weight. -/
theorem targetChronological_bornReplay_pauliMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a tr
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare Unit hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let raw (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : NativeMeasuredWord (m j)) := path.accept j
    let Ω := nativePacketUniformReference (B (physicalReadPathEnd 0 count))
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ))).2 else 0) =
    ∑ q : FutureUseMasks m 0 count,
      refMass Ω (path.fixedDirectPauliOperator W 0 count q G) *
        ∑ y : FutureUseOutcomes m raw accept 0 count,
          (amplitudeDensity (loadedSuffixPlain m B U raw accept 0 count q y ψ)).trace.re := by
  intro B m count path E W U pads raw accept Ω
  have hBorn := targetChronological_bornReplay_historyWeights hOut π split tracks cap b output P next start a tr
    hLen (1 : Matrix Unit Unit ℂ) G ψ
  refine hBorn.trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let F := path.fixedDirectPauliOperator W 0 count q G
  let φ := loadedSuffixPlain m B U raw accept 0 count q y ψ
  exact (targetChronologicalResidual_rowMass_at hOut π split tracks (targetChronologicalPhysicalEnd lam C) F φ).trans
    (mul_comm _ _)

end QSampVerif
