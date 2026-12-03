import Theorems.Lem_QSampVerif_NativeSourceAttemptPaths

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest
open scoped Matrix BigOperators Classical

/-- Reindex the actual fixed-tape source paths into the unchanged suffix
tape, source setup, independent cipher choices, and the two original
responses per attempt. The original cipher weight is exactly absorbed
into the state’s chronological first-response amplitudes. -/
theorem nativeWeightedSourceTapePaths (S : QFHEScheme) (κ L bits N W : ℕ) (P : Prover)
    (message : Qubits (N*rspAttemptCoinWidth S κ L bits + W) → ℕ → Str)
    (effect : Qubits (N*rspAttemptCoinWidth S κ L bits + W) → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (ψ : QState P.n) :
    let width := N*rspAttemptCoinWidth S κ L bits
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let cipher := rspCoinTapeSections S κ L bits N
    let all := qubitsAppendEquiv width W
    let seed (setup : Fin N → RSPAttemptSetupCoins bits) (crypto : Fin N → RSPAttemptCipherCoins S κ L)
        (extra : Qubits W) := all.symm (cipher.symm (setup,crypto),extra)
    rspFairAverage (fun tape : Qubits (width+W) =>
      ∑ a : Path P 0 (2*N),
        let u := pathState P (message tape) 0 (2*N) a ψ
        ((effect tape (pathTranscript P (message tape) 0 (2*N) a))*Matrix.vecMulVec u (star u)).trace.re) =
      (((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹) *
        ∑ extra : Qubits W, ∑ setup : Fin N → RSPAttemptSetupCoins bits,
          ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L, ∑ a : AttemptPath P 0 N,
            let tape := seed setup crypto extra
            let u := weightedAttemptPathState P (message tape) (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N a ψ
            ((effect tape (attemptPathTranscript P (message tape) 0 N a))*Matrix.vecMulVec u (star u)).trace.re := by
  intro width setupWidth cipher all seed
  let G (tape : Qubits (width+W)) :=
    ∑ a : Path P 0 (2*N), let u := pathState P (message tape) 0 (2*N) a ψ
      ((effect tape (pathTranscript P (message tape) 0 (2*N) a))*Matrix.vecMulVec u (star u)).trace.re
  let F (extra : Qubits W) (setup : Fin N → RSPAttemptSetupCoins bits)
      (crypto : Fin N → RSPAttemptCipherCoins S κ L) := G (seed setup crypto extra)
  let w : ℝ := (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N
  have hSeparate : rspFairAverage G =
      ((2 : ℝ)^W)⁻¹ * ∑ extra : Qubits W, rspFairAverage (fun source : Qubits width => G (all.symm (source,extra))) := by
    rw [rspFairAverage]
    have hs : (∑ tape, G tape) = ∑ source : Qubits width, ∑ extra : Qubits W, G (all.symm (source,extra)) := by
      simpa only [all.symm_apply_apply] using
        (all.sum_comp (fun p => G (all.symm p))).trans (Fintype.sum_prod_type _)
    rw [hs,Finset.sum_comm,pow_add,mul_inv_rev,mul_assoc,Finset.mul_sum]
    rfl
  have hCipher (extra : Qubits W) : rspFairAverage (fun source : Qubits width => G (all.symm (source,extra))) =
      ((2 : ℝ)^(N*setupWidth))⁻¹ * ∑ setup : Fin N → RSPAttemptSetupCoins bits,
        ∑ crypto : Fin N → RSPAttemptCipherCoins S κ L, w * F extra setup crypto := by
    have h : (fun source : Qubits width => G (all.symm (source,extra))) =
        fun source => F extra (cipher source).1 (cipher source).2 := by
      funext source
      change G (all.symm (source,extra)) = G (all.symm (cipher.symm (cipher source),extra))
      rw [cipher.symm_apply_apply]
    rw [h]
    exact sourceCipherWeightedTapeExpectation S κ L bits N (F extra)
  change rspFairAverage G = _
  rw [hSeparate]
  simp_rw [hCipher]
  rw [← Finset.mul_sum,← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro extra _
  apply Finset.sum_congr rfl
  intro setup _
  apply Finset.sum_congr rfl
  intro crypto _
  let tape := seed setup crypto extra
  unfold F G
  rw [Finset.mul_sum]
  let T (a : AttemptPath P 0 N) :=
    let u := weightedAttemptPathState P (message tape) (fun i => sourceCipherAmplitude S κ L (2*i)) 0 N a ψ
    ((effect tape (attemptPathTranscript P (message tape) 0 N a))*Matrix.vecMulVec u (star u)).trace.re
  change _ = ∑ a, T a
  rw [← (pathAttemptEquiv P 0 N).sum_comp T]
  apply Finset.sum_congr rfl
  intro a _
  have hState := weightedAttemptPathState_cipher P S κ L (message tape) 0 N a ψ
  have hTrace := attemptPathTranscript_eq P (message tape) 0 N a
  dsimp only [T]
  rw [hState,hTrace,sourceCipherWeightedPath_density S κ L 0 N P (message tape),Matrix.mul_smul,Matrix.trace_smul]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,w,tape,Nat.mul_zero]

end QSampVerif.NativeFixedTranscript
