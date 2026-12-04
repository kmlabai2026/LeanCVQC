import Theorems.Lem_QSampVerif_NativeSourceCanonicalHighRemainder
import Theorems.Lem_QSampVerif_NativeSourceMinoritySetupAverage

set_option autoImplicit false
set_option maxRecDepth 13600
set_option maxHeartbeats 5500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- The measured source control passes the exact original score and
shortage condition before the later Bell reply and target readout. -/
noncomputable def nativeSourcePassEffect (n K C₀ d : ℕ) (request : ℕ → RSPAttemptRequest)
    (h : List NativeSourcePublicRecord) : Matrix (Qubits n) (Qubits n) ℂ :=
  if rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) then 1 else 0

theorem nativeSourcePassEffect_isEffect (n K C₀ d : ℕ) (request : ℕ → RSPAttemptRequest)
    (h : List NativeSourcePublicRecord) :
    (nativeSourcePassEffect n K C₀ d request h).PosSemidef ∧ (1-nativeSourcePassEffect n K C₀ d request h).PosSemidef := by
  unfold nativeSourcePassEffect
  split
  · rw [sub_self]
    exact ⟨Matrix.PosSemidef.one,Matrix.PosSemidef.zero⟩
  · rw [sub_zero]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.one⟩

/-- Sum the many-minority signed terms with the original source
acceptance mass as the common positive endpoint bound. The Bell
filter first averages the original setups of each marked term. -/
theorem nativeSourceCanonicalMinorityRemainder_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (hd : 0 < d) (hdK : d ≤ modes.length) (error : ℝ) (hError : 0 ≤ error) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let setupMass := (Fintype.card Setup : ℝ)⁻¹
    let coins (θ : Setup) := nativeSourceSetupAttemptCoins S κ L θ baseline
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice C₀ K d (coins θ)) K rounds
    let request (θ : Setup) := rspIndexedRequest C₀ d modes (coins θ)
    let keptAnchor (θ : Setup) := nativeSourceWindowKeptAnchor (windows θ) anchor
    let axes (θ : Setup) := nativeSourceWindowKeptAxes (windows θ) (request θ)
    let choose (θ : Setup) := nativeWindowChoice reference (sourceFirstDecoder code) (keptAnchor θ) (axes θ)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let α := (8-5*Real.sqrt 2)/2
    let pay (q : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d q.keeps.val q.tests.val q.wins.val q.aborted then
      Real.exp (s*q.failures.val) else 0
    let side (b : Bool) (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
      if hFull : (windows θ).before.length = K then
        nativeSourcePairedSideMass (nativeSourcePassEffect P.n K C₀ d (request θ))
          (nativeSourceMarkedPairWindows P S κ L (windows θ) (keptAnchor θ) (sourceFirstDecoder code)
            (fun i _ => request θ i) (choose θ) (zeroState P.n) (zeroState P.n)
            (fun i => nativeSourceCanonicalMode d T f (Fin.cast hFull i))) b
      else 0
    (∀ (θ : Setup) (tape : RSPMarkedTape K) (i : Fin rounds) (a : A),
      let msg := (nativeSourceHistoryInputs_ofAdvice S κ L θ tape (fun _ => a)).message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤
      Real.exp ((101/100 : ℝ)*d)+error) →
    ∀ (signed : Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ),
    (∀ T f, T.card < d →
      |setupMass * ∑ θ : Setup, signed θ T f| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*T.card) *
        Real.sqrt (setupMass * ∑ θ : Setup, side false θ T f) * Real.sqrt (setupMass * ∑ θ : Setup, side true θ T f)) →
    |setupMass * ∑ θ : Setup, ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed θ T f| ≤
      Real.exp (-(315/100 : ℝ)*d)+error := by
  intro K A Setup setupMass coins windows request keptAnchor axes choose s α pay side hFit hTrial hMoment signed hCross
  let E (θ : Setup) := nativeSourcePassEffect P.n K C₀ d (request θ)
  have hEffect (θ : Setup) (h : List NativeSourcePublicRecord) : (E θ h).PosSemidef ∧ (1-E θ h).PosSemidef :=
    nativeSourcePassEffect_isEffect P.n K C₀ d (request θ) h
  have hReject (θ : Setup) (record : List NativeSourcePublicRecord)
      (hb : rspAttemptChecks C₀ d K (nativeSourceGroupedLog K (request θ) record) = false) : E θ record = 0 := by
    simp only [E,nativeSourcePassEffect,hb,Bool.false_eq_true,if_false]
  have hSide (b : Bool) (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : 0 ≤ side b θ T f := by
    unfold side
    split
    · rename_i hFull
      let mode (i : Fin (windows θ).before.length) := nativeSourceCanonicalMode d T f (Fin.cast hFull i)
      let x := nativeSourceMarkedPairWindows P S κ L (windows θ) (keptAnchor θ) (sourceFirstDecoder code)
        (fun i _ => request θ i) (choose θ) (zeroState P.n) (zeroState P.n) mode
      have hX := nativeSourceMarkedPairWindows_nonneg P S κ L (windows θ) (keptAnchor θ) (sourceFirstDecoder code)
        (fun i _ => request θ i) (choose θ) (zeroState P.n) (zeroState P.n) mode
      have h := nativeSourcePairedHistory_observable_le (E θ) (fun h => (hEffect θ h).1) x hX
      cases b
      · exact h.1
      · exact h.2.1
    · exact le_rfl
  refine nativeSourceMinoritySetupAverage_le S reference P C₀ d κ L modes code clip anchor hd hdK error hError
    side signed hSide hMoment ?_ hCross
  intro right θ T f hLess
  unfold side
  split
  · rename_i hFull
    exact nativeSourceCanonicalReplay_le S reference right P C₀ d κ L modes code clip anchor θ baseline T hLess.le f (E θ)
      (fun h => (hEffect θ h).2) hFull (hFit θ (sourceStoppedCanonicalTape T f)) hTrial (hReject θ)
  · apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => by unfold nativeSourceMarkedAdviceWeight nativeSourceCipherWeight sourceDiagnosticExactLaw; positivity)
    · unfold nativeSourceSparseAcceptedMass
      apply Finset.sum_nonneg
      intro h _
      dsimp only
      split <;> first | exact le_rfl | unfold bornWeight; positivity

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
