import Theorems.Lem_QSampVerif_ProtocolTargetHonestEvent

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout NativeEvalProgram
open scoped Classical

noncomputable section

/-- Once the original initialized histories carry the full incoming
mass, their exact target law accounts for the entire native experiment. -/
theorem runFrom_compiledTargetLaw_of_initializedPrefixes
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (first count tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (initialized : Path P first count → Prop)
    (hLaws : ∀ a : Path P first count, initialized a →
      let leaf := adaptivePath P next first count a history ψ
      ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample (first+count) tail leaf.1 leaf.2 =
        bornWeight leaf.2 * compiledTargetLaw lam C sample)
    (hMass : bornWeight ψ ≤ ∑ a : Path P first count,
      if initialized a then bornWeight (adaptivePath P next first count a history ψ).2 else 0) :
    ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample first (count+tail) history ψ =
      bornWeight ψ * compiledTargetLaw lam C sample := by
  let actual (sample : Option Str) := runFrom (adaptiveParty next output) P sample first (count+tail) history ψ
  let ideal (sample : Option Str) := bornWeight ψ * compiledTargetLaw lam C sample
  have hLower (sample : Option Str) : ideal sample ≤ actual sample := by
    have hNonneg := compiledTargetLaw_nonneg lam C sample
    refine (mul_le_mul_of_nonneg_right hMass hNonneg).trans ?_
    unfold actual
    rw [Finset.sum_mul,runFrom_adaptive_splice]
    apply Finset.sum_le_sum
    intro a _
    let leaf := adaptivePath P next first count a history ψ
    by_cases ha : initialized a
    · rw [if_pos ha]
      exact (hLaws a ha sample).ge
    · rw [if_neg ha,zero_mul]
      exact runFrom_nonneg _ _ _ _ _ _ _
  have hCompiled : HasSum (compiledTargetLaw lam C) 1 := by
    simpa only [compiledTargetLaw_none,add_zero] using
      hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
  have hIdeal : HasSum ideal (bornWeight ψ) := by
    simpa only [ideal,mul_one] using hCompiled.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := runFrom_hasSum ..
  intro sample
  refine le_antisymm (le_of_not_gt ?_) (hLower sample)
  intro hStrict
  have h := Summable.tsum_lt_tsum hLower (show ideal sample < actual sample from hStrict)
    hIdeal.summable hActual.summable
  rw [hIdeal.tsum_eq,hActual.tsum_eq] at h
  exact (lt_irrefl _ h)

end

end QSampVerif.HNTest.NativeMeasurement
