import Theorems.Lem_QSampVerif_NativeSourceCanonicalLowPayoffs
import Theorems.Lem_QSampVerif_NativeSourceLowPayoffRange
import Theorems.Lem_QSampVerif_NativeSourceOriginalReplayInputs

set_option autoImplicit false
set_option maxRecDepth 11400
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- Both canonical source-only endpoints obey the same unit range
and marked-advice comparison used to calibrate the original moment.
The signed payoff also has unit absolute range under the literal
original terminal effect. -/
theorem nativeSourceCanonicalLowPayoffs_range {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (T : Finset (Fin modes.length)) (f : ↥T → SourceDefectFamily) (hT : T.card < d)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef ∧ (1-effect h).PosSemidef)
    (hReject : ∀ h, rspAttemptChecks C₀ d modes.length h = false → effect h = 0) :
    let A := NativeSourceMarkedAdvice S κ L
    let tape := sourceStoppedCanonicalTape T f
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    (∀ (i : Fin rounds) (a : A), let msg := (draw a).message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    let v := nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor setup (fun i => (baseline i).1) T f effect
    |v.1| ≤ 1 ∧ (∀ right, v.2 right ∈ Set.Icc 0 1) ∧
      ∀ right, v.2 right ≤ ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
          (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  intro A tape draw hFit hTrial v
  let sourceCoins := nativeSourceSetupAttemptCoins S κ L setup baseline
  let request := rspIndexedRequest C₀ d modes sourceCoins
  let K := modes.length
  let windows := rspSourceKeepWindows (rspIndexedChoice C₀ K d sourceCoins) K rounds
  let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
  let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor (nativeSourceWindowKeptAxes windows request)
  let E (h : List NativeSourcePublicRecord) := effect (nativeSourceGroupedLog K request h)
  let pass := nativeSourcePassEffect P.n K C₀ d request
  have hCoins : sourceCoins = rspSourceSectionCoins setup (fun i => (baseline i).1) :=
    nativeSourceSetupAttemptCoins_sections S κ L setup baseline
  have hValue : v = nativeSourceLowPayoffsAtRequest S reference P C₀ d κ L modes code anchor
      (rspIndexedChoice C₀ K d sourceCoins) request T f effect := by
    unfold v nativeSourceCanonicalLowPayoffs request
    rw [hCoins]
  by_cases hFull : windows.before.length = K
  · let mode (i : Fin windows.before.length) := nativeSourceCanonicalMode d T f (Fin.cast hFull i)
    let paired := nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
      (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode
    have hC (h : List NativeSourcePublicRecord) : (pass h).PosSemidef ∧ (1-pass h).PosSemidef :=
      nativeSourcePassEffect_isEffect P.n K C₀ d request h
    have hPass (h : List NativeSourcePublicRecord) (e : rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) = false) :
        pass h = 0 := by
      simp only [pass,nativeSourcePassEffect,e,Bool.false_eq_true,if_false]
    have hTerminal (h : List NativeSourcePublicRecord)
        (e : rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) = false) : E h = 0 := hReject _ e
    have hNonneg := nativeSourcePairedHistory_observable_le pass (fun h => (hC h).1) paired
      (nativeSourceMarkedPairWindows_nonneg P S κ L windows keptAnchor (sourceFirstDecoder code)
        (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode)
    have hv : v = (nativeSourceHistoryObservable P.n windows.before.length E
        (nativeSourcePairedDensity P.n windows.before.length paired), fun right => nativeSourcePairedSideMass pass paired right) := by
      rw [hValue]
      unfold nativeSourceLowPayoffsAtRequest
      dsimp only
      rw [dif_pos hFull]
    rw [hv]
    refine ⟨@nativeSourceCanonicalReplay_signed_abs_le_one rounds bits S reference P C₀ d κ L modes code clip anchor setup baseline
      T hT.le f E (fun h => hEffect _) hFull hFit hTrial hTerminal,?_,?_⟩
    · intro right
      refine ⟨?_,@nativeSourceCanonicalReplay_le_one rounds bits S reference right P C₀ d κ L modes code clip anchor setup baseline
        T hT.le f pass (fun h => (hC h).2) hFull hFit hTrial hPass⟩
      cases right
      · exact hNonneg.1
      · exact hNonneg.2.1
    · intro right
      exact @nativeSourceCanonicalReplay_le rounds bits S reference right P C₀ d κ L modes code clip anchor setup baseline
        T hT.le f pass (fun h => (hC h).2) hFull hFit hTrial hPass
  · have hv : v = (0,fun _ => 0) := by
      rw [hValue]
      unfold nativeSourceLowPayoffsAtRequest
      dsimp only
      rw [dif_neg hFull]
    rw [hv]
    refine ⟨by simpa only [Prod.fst,abs_zero] using (zero_le_one : (0 : ℝ) ≤ 1),
      fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => ?_⟩
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg
    · exact Finset.prod_nonneg fun i _ => by unfold nativeSourceMarkedAdviceWeight nativeSourceCipherWeight sourceDiagnosticExactLaw; positivity
    · unfold nativeSourceSparseAcceptedMass
      apply Finset.sum_nonneg
      intro h _
      dsimp only
      split <;> first | exact le_rfl | unfold bornWeight; positivity

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
