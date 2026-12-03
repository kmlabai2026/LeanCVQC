import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HNTest.NativeMeasurement
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Pull a history-dependent continuation effect through the actual
native rounds, using their original chronological report instrument. -/
def adaptiveTerminalEffect (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (start count : ℕ) (past : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  ∑ a : Path P start count,
    let K := adaptivePathKraus P next start count a past
    let transcript := past ++ (adaptiveRecords P next start count a past).map Prod.snd
    Kᴴ * finish transcript * K

theorem adaptiveTerminalEffect_bounded (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ) (hFinish : ∀ tr, IndependentEnsembleHybrid.IsEffect (finish tr))
    (start count : ℕ) (past : Transcript) : IndependentEnsembleHybrid.IsEffect (adaptiveTerminalEffect P next finish start count past) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let K (a : Path P start count) := adaptivePathKraus P next start count a past
  let E (a : Path P start count) := finish (past ++ (adaptiveRecords P next start count a past).map Prod.snd)
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hFinish _).1.conjTranspose_mul_mul_same (K a)),?_⟩
  have hGram : (∑ a, (K a)ᴴ * K a) = 1 := by
    refine (adaptivePathKraus_gram P next start count past).trans ?_
    ext x y
    by_cases h : x = y <;> simp only [Matrix.one_apply,h,if_true,if_false]
  change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - ∑ a, (K a)ᴴ * E a * K a).PosSemidef
  rw [← hGram,← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro a _
  have h := (hFinish (past ++ (adaptiveRecords P next start count a past).map Prod.snd)).2.conjTranspose_mul_mul_same (K a)
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] using h

theorem adaptiveTerminalEffect_quad (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (start count : ℕ) (past : Transcript) (ψ : QState P.n) :
    quad (adaptiveTerminalEffect P next finish start count past) ψ =
      ∑ a : Path P start count,
        let branch := adaptivePath P next start count a past ψ
        quad (finish branch.1) branch.2 := by
  unfold adaptiveTerminalEffect
  simp only [quad,Matrix.sum_mulVec,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hTranscript : (adaptivePath P next start count a past ψ).1 =
      past ++ (adaptiveRecords P next start count a past).map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next start count a past ψ)
  rw [hTranscript,← adaptivePathKraus_apply]
  simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

/-- Applying one ordered continuation input marginal after the literal
adaptive rounds remains a single linear expectation on the prior marginal. -/
theorem adaptiveTerminalEffect_fibers (P : Prover) {m : ℕ} (e : Fin P.n ↪ Fin m)
    (next : Transcript → Str) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (past : Transcript) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ s : {j : Fin m // j ∉ Set.range e} → Bool, ∑ a : Path P i k,
      let branch := adaptivePath P next i k a past (fun u => ψ (split.symm (u,s)))
      (quad (finish branch.1) branch.2).re) =
    ((adaptiveTerminalEffect P next finish i k past) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro split
  simp_rw [← Complex.re_sum,← adaptiveTerminalEffect_quad]
  rw [referenceMarginal_quad_trace]

end

end QSampVerif.NativeFixedTranscript
