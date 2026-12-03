import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RealCompilerLayout IndependentEnsembleHybrid
open scoped Classical

noncomputable section

/-- Testing a finite set of accepted strings is exactly the sum of their
literal outcome probabilities on the same adaptive physical experiment. -/
theorem runFrom_event_eq_sum (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (start tail : ℕ) (history : Transcript) (ψ : QState P.n) (event : Finset Str) :
    let accept (tr : Transcript) := ((output tr).map (fun s => decide (s ∈ event))).getD false
    runFrom (party next accept) P (some [true]) start tail history ψ =
      ∑ s ∈ event, runFrom (adaptiveParty next output) P (some s) start tail history ψ := by
  intro accept
  change runFrom (adaptiveParty next (fun tr => some [accept tr])) P (some [true]) start tail history ψ = _
  simp only [runFrom_eq_adaptivePaths]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro path _
  let leaf := adaptivePath P next start tail path history ψ
  change (if some [accept leaf.1] = some [true] then bornWeight leaf.2 else 0) =
    ∑ s ∈ event, if output leaf.1 = some s then bornWeight leaf.2 else 0
  cases h : output leaf.1 with
  | none => simp [accept,h]
  | some s =>
    by_cases hs : s ∈ event
    · rw [Finset.sum_eq_single_of_mem s hs]
      · simp [accept,h,hs]
      · intro q _ hq
        simp [Ne.symm hq]
    · rw [Finset.sum_eq_zero]
      · simp [accept,h,hs]
      · intro q hq
        have hne : s ≠ q := fun he => hs (he.symm ▸ hq)
        simp [hne]

/-- A lower bound for each accepted output event controls honest rejection
and total variation with the same additive error. The event can group as
many distinct samples as the honest source comparison requires. -/
theorem honest_output_bounds_of_events (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ)
    (hEvents : ∀ event : Finset Str, (∑ s ∈ event, compiledTargetLaw lam C (some s)) - ε ≤
      ∑ s ∈ event, outDist V P lam C (some s)) :
    outDist V P lam C none ≤ ε ∧
      tvDist (outDist V P lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  let μ := outDist V P lam C
  let ν := compiledTargetLaw lam C
  let delta (z : Option Str) := ν z-μ z
  let deficit (s : Str) := max (delta (some s)) 0
  have hμ : HasSum μ 1 := outDist_hasSum V P lam C
  have hν : HasSum ν 1 := by
    simpa only [ν,compiledTargetLaw_none,add_zero] using
      hasSum_option_real ν (compiledTargetLaw_hasSum_some lam C)
  have hD : HasSum delta 0 := by simpa only [sub_self] using hν.sub hμ
  have hAbs : Summable (fun z => |delta z|) := hD.summable.abs
  have hDeficit : Summable deficit := Summable.of_nonneg_of_le
    (fun _ => le_max_right _ _) (fun s => max_le (le_abs_self _) (abs_nonneg _))
    (hAbs.comp_injective (Option.some_injective Str))
  have hDeficitTotal : (∑' s, deficit s) ≤ ε := by
    apply hDeficit.tsum_le_of_sum_le
    intro event
    let positive := event.filter (fun s => 0 < delta (some s))
    have hSum : ∑ s ∈ event, deficit s = ∑ s ∈ positive, delta (some s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : 0 < delta (some s)
      · rw [if_pos h,show deficit s = _ from max_eq_left h.le]
      · rw [if_neg h,show deficit s = _ from max_eq_right (le_of_not_gt h)]
    rw [hSum,show (∑ s ∈ positive, delta (some s)) =
      (∑ s ∈ positive, ν (some s))-(∑ s ∈ positive, μ (some s)) from
        Finset.sum_sub_distrib (fun s => ν (some s)) (fun s => μ (some s))]
    change (∑ s ∈ positive, ν (some s))-(∑ s ∈ positive, μ (some s)) ≤ ε
    linarith [hEvents positive]
  have hReject : μ none ≤ ∑' s, deficit s := by
    have hSome := hasSum_option_real delta (hD.summable.comp_injective (Option.some_injective Str)).hasSum
    have hNone : delta none = -μ none := by simp [delta,ν,compiledTargetLaw_none]
    have hTotal := hSome.unique hD
    rw [hNone] at hTotal
    change (∑' s : Str, delta (some s)) + -μ none = 0 at hTotal
    have hLe := (hD.summable.comp_injective (Option.some_injective Str)).tsum_le_tsum
      (fun s => le_max_left (delta (some s)) 0) hDeficit
    change (∑' s : Str, delta (some s)) ≤ ∑' s, deficit s at hLe
    linarith
  refine ⟨hReject.trans hDeficitTotal,?_⟩
  let positivePart (z : Option Str) := max (delta z) 0
  have hPositiveNone : positivePart none = 0 := by
    unfold positivePart delta
    rw [show ν none = 0 from compiledTargetLaw_none lam C,zero_sub,max_eq_right]
    exact neg_nonpos.mpr (outDist_nonneg V P lam C none)
  have hPositive : HasSum positivePart (∑' s, deficit s) := by
    simpa only [hPositiveNone,add_zero] using hasSum_option_real positivePart hDeficit.hasSum
  have hAbsIdentity (z : Option Str) : |μ z-ν z| = 2*positivePart z-delta z := by
    rw [abs_sub_comm]
    change |delta z| = 2*max (delta z) 0-delta z
    by_cases h : 0 ≤ delta z
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
    · rw [abs_of_nonpos (le_of_not_ge h),max_eq_right (le_of_not_ge h)]
      ring
  have hSum : HasSum (fun z => |μ z-ν z|) (2*(∑' s, deficit s)) := by
    simpa only [hAbsIdentity,sub_zero] using (hPositive.mul_left 2).sub hD
  rw [compiledTargetCircuit_pushSome,tvDist,hSum.tsum_eq]
  linarith

/-- Pull any accepted event back to the original preparation boundary.
The effect includes the literal verifier messages, outputs and physical
reply paths of the full prover continuation. -/
theorem outDist_sum_eq_preparation_event (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (start tail : ℕ) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = start+tail) :
    let x := commonInput lam C
    (∑ s ∈ event, outDist V P lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
      ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 start,
        let tape := List.ofFn seed
        let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
        let accept := fun tr => ((V.output (V.view x tape tr)).map (fun s => decide (s ∈ event))).getD false
        let init := adaptivePath P next 0 start a [] (zeroState P.n)
        (quad (adaptiveEffect P next accept start tail init.1) init.2).re := by
  intro x
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let next (seed : Qubits (V.coinLen x)) (tr : Transcript) :=
    (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x)
  let output (seed : Qubits (V.coinLen x)) (tr : Transcript) := V.output (V.view x (List.ofFn seed) tr)
  let accept (seed : Qubits (V.coinLen x)) (tr : Transcript) :=
    ((output seed tr).map (fun s => decide (s ∈ event))).getD false
  let initial (seed : Qubits (V.coinLen x)) (a : Path P 0 start) :=
    adaptivePath P (next seed) 0 start a [] (zeroState P.n)
  have hOut (s : Str) : outDist V P lam C (some s) = w * ∑ seed, ∑ a : Path P 0 start,
    runFrom (adaptiveParty (next seed) (output seed)) P (some s) start tail (initial seed a).1 (initial seed a).2 := by
    unfold outDist
    rw [hRounds]
    refine congrArg (fun z : ℝ => w*z) (Finset.sum_congr rfl fun seed _ => ?_)
    change runFrom (adaptiveParty (next seed) (output seed)) P (some s) 0 (start+tail) [] (zeroState P.n) = _
    simpa only [Nat.zero_add] using
      runFrom_adaptive_splice P (next seed) (output seed) (some s) 0 start tail [] (zeroState P.n)
  simp only [hOut,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let init := initial seed a
  rw [← runFrom_eq_adaptiveEffect]
  exact (runFrom_event_eq_sum P (next seed) (output seed) start tail init.1 init.2 event).symm

end

end QSampVerif.HNTest.NativeMeasurement
