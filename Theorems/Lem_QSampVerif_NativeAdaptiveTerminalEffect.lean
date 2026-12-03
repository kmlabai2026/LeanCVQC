import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence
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

/-- Open the first measured round of a terminal effect with the literal
raw report and the state conditioned on that report. -/
theorem adaptiveTerminalEffect_first (P : Prover) (next : Transcript → Str)
    (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (past : Transcript) (ψ : QState P.n) (s : RoundStep P.n) (hStep : P.steps[i]? = some s) :
    (quad (adaptiveTerminalEffect P next finish i (k+1) past) ψ).re =
      ∑ a : Qubits s.outW.length,
        (quad (adaptiveTerminalEffect P next finish (i+1) k (past ++ [(next past,List.ofFn a)]))
          (rawResponse (some s) (next past) (List.ofFn a) ψ)).re := by
  rw [adaptiveTerminalEffect_quad,Complex.re_sum]
  change (∑ a : Outcome P.steps[i]? × Path P (i+1) k, _) = _
  rw [Fintype.sum_prod_type]
  let term (step : Option (RoundStep P.n)) (a : Outcome step) (b : Path P (i+1) k) :=
    let leaf := adaptivePath P next (i+1) k b (past ++ [(next past,reply step a)])
      (response step (next past) ψ a)
    (quad (finish leaf.1) leaf.2).re
  have hSplit (step : Option (RoundStep P.n)) (a : Outcome step) :
      (∑ b : Path P (i+1) k, term step a b) =
      (quad (adaptiveTerminalEffect P next finish (i+1) k (past ++ [(next past,reply step a)]))
        (rawResponse step (next past) (reply step a) ψ)).re := by
    rw [adaptiveTerminalEffect_quad,Complex.re_sum,rawResponse_reply]
  change (∑ a : Outcome P.steps[i]?, ∑ b : Path P (i+1) k, term P.steps[i]? a b) = _
  simp_rw [hSplit]
  rw [hStep]
  rfl

/-- Two earlier prefixes induce the same adaptive continuation
operator when their subsequent outgoing commands and final effects
agree on the same chronological raw reports. -/
theorem adaptiveTerminalEffect_congr_prefix (P : Prover) (A B : Transcript → Str)
    (finishA finishB : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (p q : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k → A (p ++ tail) = B (q ++ tail))
    (hFinish : ∀ tail : Transcript, tail.length = k → finishA (p ++ tail) = finishB (q ++ tail)) :
    adaptiveTerminalEffect P A finishA i k p = adaptiveTerminalEffect P B finishB i k q := by
  unfold adaptiveTerminalEffect
  apply Finset.sum_congr rfl
  intro a _
  have hK : adaptivePathKraus P A i k a p = adaptivePathKraus P B i k a q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    obtain ⟨tail,φ,_,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a ψ hSend
    rw [adaptivePathKraus_apply,adaptivePathKraus_apply,hA,hB]
  let zero := zeroState P.n
  obtain ⟨tail,φ,hLen,hA,hB⟩ := adaptivePath_sharedSuffix P A B i k p q a zero hSend
  have hTrA : p ++ (adaptiveRecords P A i k a p).map Prod.snd = p ++ tail := by
    have h := congrArg Prod.fst (adaptivePath_eq_replay P A i k a p zero)
    rw [hA] at h
    exact h.symm
  have hTrB : q ++ (adaptiveRecords P B i k a q).map Prod.snd = q ++ tail := by
    have h := congrArg Prod.fst (adaptivePath_eq_replay P B i k a q zero)
    rw [hB] at h
    exact h.symm
  dsimp only
  rw [hK,hTrA,hTrB,hFinish tail hLen]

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
