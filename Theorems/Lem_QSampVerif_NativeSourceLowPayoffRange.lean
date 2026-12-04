import Theorems.Lem_QSampVerif_NativeSourceCanonicalReplay
import Theorems.Lem_QSampVerif_NativeSourceHistoryNormalization
import Theorems.Lem_QSampVerif_NativeSourceTestCoinAverage
import Theorems.Lem_QSampVerif_NativeSourceOriginalTagSetup

set_option autoImplicit false
set_option maxRecDepth 13300
set_option maxHeartbeats 5200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- A protected raw history retains the original unit Born mass before
its selected side and acceptance filters. -/
theorem nativeSourceSparseAcceptedMass_le_one {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x : NativeSourceHistoryInputs rounds modes.length bits) :
    nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor x ≤ 1 := by
  let ψ := nativeArenaHistoryKet (x.sparseStep S reference right P C₀ d κ L modes code clip anchor
    (x.retain S C₀ κ L d modes)) (zeroState P.n) rounds
  let full := nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) rounds
  have hBorn (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) : bornWeight (full p) = bornWeight (ψ p) := by
    have h := x.history_eq_sparse S reference right P C₀ d κ L modes code clip anchor (x.retain S C₀ κ L d modes)
      (fun j _ => x.retain_false_policy S C₀ κ L d modes j) rounds le_rfl p
    exact (congrArg bornWeight h).trans (bornWeight_onRegister _ _)
  refine le_trans ?_ (x.history_sum_bornWeight S reference right P C₀ d κ L modes code clip anchor rounds le_rfl).le
  unfold nativeSourceSparseAcceptedMass
  apply Finset.sum_le_sum
  intro p _
  change (if _ then bornWeight (ψ p) else 0) ≤ bornWeight (full p)
  rw [hBorn p]
  split
  · rfl
  · unfold bornWeight
    positivity

theorem nativeSourceMarkedAdviceWeight_array_sum (S : QFHEScheme) (κ L rounds : ℕ) :
    (∑ a : Fin rounds → NativeSourceMarkedAdvice S κ L, ∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) = 1 := by
  have hAxes : ∑ a : Fin 8 → Axis, sourceDiagnosticExactLaw a = 1 := by
    simp only [sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [one_div]
    exact mul_inv_cancel₀ (by positivity)
  have hRest : (∑ _ : Qubits 20, ((2 : ℝ)^20)⁻¹) = 1 := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  unfold NativeSourceMarkedAdvice
  rw [Fintype.sum_prod_type]
  simp only [nativeSourceMarkedAdviceWeight,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,hRest,mul_one,hAxes]
  simpa only [Fintype.sum_prod_type] using nativeSourceCipherWeight_sum S κ L

/-- Each actual fixed-setup marked endpoint has range at most one.
The comparison uses its independently advised original physical
execution and removes the stopping and selected-response guards. -/
theorem nativeSourceCanonicalReplay_le_one {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (T : Finset (Fin modes.length)) (hT : T.card ≤ d) (family : ↥T → SourceDefectFamily)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hContract : ∀ h, (1-effect h).PosSemidef) :
    let A := NativeSourceMarkedAdvice S κ L
    let tape := sourceStoppedCanonicalTape T family
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length rounds
    let request := rspIndexedRequest C₀ d modes coins
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let axes := nativeSourceWindowKeptAxes windows request
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor axes
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    ∀ (hFull : windows.before.length = modes.length),
    let mode (k : Fin windows.before.length) := nativeSourceCanonicalMode d T family (Fin.cast hFull k)
    (∀ (i : Fin rounds) (a : A), let msg := (draw a).message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ h, rspAttemptChecks C₀ d modes.length (nativeSourceGroupedLog modes.length request h) = false → effect h = 0) →
    nativeSourcePairedSideMass effect
      (nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
        (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode) right ≤ 1 := by
  intro A tape fixed coins pick windows request keptAnchor axes choose draw hFull mode hFit hTrial hReject
  refine (nativeSourceCanonicalReplay_le S reference right P C₀ d κ L modes code clip anchor setup baseline
    T hT family effect hContract hFull hFit hTrial hReject).trans ?_
  rw [← nativeSourceMarkedAdviceWeight_array_sum S κ L rounds]
  apply Finset.sum_le_sum
  intro a _
  conv_rhs => rw [← mul_one (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i))]
  exact mul_le_mul_of_nonneg_left (nativeSourceSparseAcceptedMass_le_one S reference right P C₀ d κ L modes code clip
    anchor (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a))
    (Finset.prod_nonneg (fun i _ => by unfold nativeSourceMarkedAdviceWeight nativeSourceCipherWeight sourceDiagnosticExactLaw; positivity))

/-- The signed payoff of one below-cutoff physical term has absolute
value at most one for every fixed original setup. -/
theorem nativeSourceCanonicalReplay_signed_abs_le_one {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (setup : Fin rounds → RSPAttemptSetupCoins bits)
    (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (T : Finset (Fin modes.length)) (hT : T.card ≤ d) (family : ↥T → SourceDefectFamily)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ h, (effect h).PosSemidef ∧ (1-effect h).PosSemidef) :
    let A := NativeSourceMarkedAdvice S κ L
    let tape := sourceStoppedCanonicalTape T family
    let fixed := nativeSourceHistoryInputs_ofAdvice S κ L setup tape baseline
    let coins := fun j => rspAttemptCoinsAt S κ L bits j fixed.original
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length rounds
    let request := rspIndexedRequest C₀ d modes coins
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let axes := nativeSourceWindowKeptAxes windows request
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor axes
    let draw (a : A) := nativeSourceHistoryInputs_ofAdvice S κ L setup tape (fun _ => a)
    ∀ (hFull : windows.before.length = modes.length),
    let mode (k : Fin windows.before.length) := nativeSourceCanonicalMode d T family (Fin.cast hFull k)
    (∀ (i : Fin rounds) (a : A), let msg := (draw a).message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ h, rspAttemptChecks C₀ d modes.length (nativeSourceGroupedLog modes.length request h) = false → effect h = 0) →
    |nativeSourceHistoryObservable P.n windows.before.length effect
      (nativeSourcePairedDensity P.n windows.before.length
        (nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
          (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode))| ≤ 1 := by
  intro A tape fixed coins pick windows request keptAnchor axes choose draw hFull mode hFit hTrial hReject
  let paired := nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
    (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode
  have hPair : ∀ v, 0 ≤ paired v :=
    nativeSourceMarkedPairWindows_nonneg P S κ L windows keptAnchor (sourceFirstDecoder code)
      (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode
  have h := nativeSourcePairedHistory_observable_le effect (fun h => (hEffect h).1) paired hPair
  have hOne (right : Bool) : nativeSourcePairedSideMass effect paired right ≤ 1 :=
    nativeSourceCanonicalReplay_le_one S reference right P C₀ d κ L modes code clip anchor setup baseline T hT family
      effect (fun h => (hEffect h).2) hFull hFit hTrial hReject
  exact h.2.2.trans ((Real.sqrt_le_sqrt (mul_le_one₀ (hOne false) h.2.1 (hOne true))).trans_eq Real.sqrt_one)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
