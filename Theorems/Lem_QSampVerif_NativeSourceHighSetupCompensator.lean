import Theorems.Lem_QSampVerif_NativeSourceCanonicalHighRemainder
import Theorems.Lem_QSampVerif_NativeSourcePairedShortage

set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- The signed cutoff contribution for one original setup and one
terminal observable. -/
noncomputable def nativeSourceHighWindowValue (P : Prover) (S : QFHEScheme) (κ L d : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ :=
  ∑ t : StoppedMarkedTerm windows.before.length d,
    (∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)) *
      nativeSourceHistoryObservable P.n windows.before.length effect
        (nativeSourcePairedDensity P.n windows.before.length
          (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose (zeroState P.n) (zeroState P.n)
            (nativeStoppedMarkedMode t.1.val t.2)))

/-- The multilinear stopped expansion uses this signed cutoff
contribution on each original setup. -/
theorem nativeSourceHighWindowValue_eq_switched (P : Prover) (S : QFHEScheme) (κ L d : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let finish := nativeSourceHistoryObservable P.n N effect
    let ψ := zeroState P.n
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ))
      windows anchor decode request)
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let outside (A : Finset (Fin N)) (i : Fin N) := if decide (¬(A.card < d ∨ ∃ j ∈ A, i < j)) then R i else I i
    nativeSourceHighWindowValue P S κ L d windows anchor decode request choose effect =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        (∏ i : ↥A, sourceDefectCoefficient (f i)) *
          F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩) else outside A i) := by
  intro N first next finish ψ F R I outside
  let M (A : Finset (Fin N)) (f : ↥A → SourceDefectFamily) :=
    finish (nativeSourcePairedDensity P.n N
      (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ (nativeStoppedMarkedMode A f)))
  refine (sum_stoppedMarkedTerm (fun A f => (∏ i : ↥A, sourceDefectCoefficient (f i)) * M A f)).trans ?_
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro f _
  exact congrArg (fun v : ℝ => (∏ i : ↥A, sourceDefectCoefficient (f i)) * v)
    (nativeSourceHighWindowCompensator_eq P S κ L d windows anchor decode request choose effect ψ A
      (Finset.mem_powersetCard.mp hA).2 f).symm

/-- The original setup average includes shortage settings. Their
cutoff contribution is zero under the original terminal check. -/
theorem nativeSourceHighSetupCompensator_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (hd : 0 < d) (hdK : d ≤ modes.length) (error : ℝ) (hError : 0 ≤ error) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let coins (θ : Setup) := nativeSourceSetupAttemptCoins S κ L θ baseline
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice C₀ K d (coins θ)) K rounds
    let request (θ : Setup) := rspIndexedRequest C₀ d modes (coins θ)
    let keptAnchor (θ : Setup) := nativeSourceWindowKeptAnchor (windows θ) anchor
    let axes (θ : Setup) := nativeSourceWindowKeptAxes (windows θ) (request θ)
    let choose (θ : Setup) := nativeWindowChoice reference (sourceFirstDecoder code) (keptAnchor θ) (axes θ)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let pay (q : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d q.keeps.val q.tests.val q.wins.val q.aborted then
      Real.exp (s*q.failures.val) else 0
    ∀ (effect : Setup → List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ),
    (∀ θ h, (effect θ h).PosSemidef ∧ (1-effect θ h).PosSemidef) →
    (∀ θ h, rspAttemptChecks C₀ d K (nativeSourceGroupedLog K (request θ) h) = false → effect θ h = 0) →
    (∀ (θ : Setup) (tape : RSPMarkedTape K) (i : Fin rounds) (a : A),
      let msg := (nativeSourceHistoryInputs_ofAdvice S κ L θ tape (fun _ => a)).message S reference C₀ d κ L modes i false
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤
      Real.exp ((101/100 : ℝ)*d)+error) →
    |∑ θ : Setup, (Fintype.card Setup : ℝ)⁻¹ *
      nativeSourceHighWindowValue P S κ L d (windows θ) (keptAnchor θ) (sourceFirstDecoder code)
        (fun i _ => request θ i) (choose θ) (effect θ)| ≤ Real.exp (-(264/100 : ℝ)*d)+error := by
  intro K A Setup coins windows request keptAnchor axes choose s pay effect hEffect hReject hFit hTrial hMoment
  let Y (θ : Setup) := nativeSourceHighWindowValue P S κ L d (windows θ) (keptAnchor θ) (sourceFirstDecoder code)
    (fun i _ => request θ i) (choose θ) (effect θ)
  let F (θ : Setup) := (Fintype.card Setup : ℝ)⁻¹ * Y θ
  let full (θ : Setup) := (windows θ).before.length = K
  have hFull := nativeSourceCanonicalHighRemainder_le S reference P C₀ d κ L modes code clip anchor baseline hd hdK error hError
    effect hEffect hReject hFit hTrial hMoment
  have hVanished (θ : Setup) (hShort : ¬full θ) : F θ = 0 := by
    unfold F Y nativeSourceHighWindowValue
    rw [Finset.sum_eq_zero,mul_zero]
    intro t _
    have hZero := nativeSourcePairedWindowObservable_shortage P C₀ d rounds modes (coins θ)
      (sourceFirstDecoder code) (keptAnchor θ) (choose θ) (zeroState P.n) (zeroState P.n) (effect θ)
      (nativeStoppedMarkedMode t.1.val t.2) hShort (hReject θ)
    rw [hZero,mul_zero]
  have hSplit := Fintype.sum_subtype_add_sum_subtype full F
  have hShort : (∑ θ : {θ : Setup // ¬ full θ}, F θ.val) = 0 :=
    Finset.sum_eq_zero (fun θ _ => hVanished θ.val θ.property)
  rw [hShort,add_zero] at hSplit
  change |∑ θ : Setup, F θ| ≤ _
  rw [← hSplit]
  refine le_of_eq_of_le ?_ hFull
  apply congrArg abs
  apply Finset.sum_congr rfl
  intro θ _
  unfold F Y nativeSourceHighWindowValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
