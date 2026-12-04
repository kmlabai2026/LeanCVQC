import Theorems.Lem_QSampVerif_NativeSourceCanonicalReplay
import Theorems.Lem_QSampVerif_NativeSourceHighPhysicalRemainder
import Theorems.Lem_QSampVerif_NativeSourceHighWindowCompensator

set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- The ciphertext baseline is fixed when reading the original setup
clock. The tape of marked substitutions has no role in that clock. -/
def nativeSourceSetupAttemptCoins {rounds bits : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L) :
    ℕ → RSPAttemptCoins S κ L bits :=
  fun j => rspAttemptCoinsAt S κ L bits j
    (List.ofFn ((rspCoinTapeSections S κ L bits rounds).symm (setup,fun i => (baseline i).1)))

/-- Bound the signed high remainder on the actual original full-window
setups, with the independently normalized source moment. -/
theorem nativeSourceCanonicalHighRemainder_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (baseline : Fin rounds → NativeSourceMarkedAdvice S κ L)
    (hd : 0 < d) (hdK : d ≤ modes.length) (error : ℝ) (hError : 0 ≤ error) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let coins (θ : Setup) := nativeSourceSetupAttemptCoins S κ L θ baseline
    let windows (θ : Setup) := rspSourceKeepWindows (rspIndexedChoice C₀ K d (coins θ)) K rounds
    let Θ := {θ : Setup // (windows θ).before.length = K}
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
    |∑ θ : Θ, ∑ t : StoppedMarkedTerm (windows θ.val).before.length d,
      ((Fintype.card Setup : ℝ)⁻¹ * ∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)) *
        nativeSourceHistoryObservable P.n (windows θ.val).before.length (effect θ.val)
          (nativeSourcePairedDensity P.n (windows θ.val).before.length
            (nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ.val) (sourceFirstDecoder code)
              (fun i _ => request θ.val i) (choose θ.val) (zeroState P.n) (zeroState P.n)
              (nativeStoppedMarkedMode t.1.val t.2)))| ≤
      Real.exp (-(264/100 : ℝ)*d)+error := by
  intro K A Setup coins windows Θ request keptAnchor axes choose s pay effect hEffect hReject hFit hSecond hMoment
  apply nativeSourceHighPhysicalRemainder_of_replay S reference P C₀ d κ L modes code clip anchor hd hdK error hError windows
    (fun θ => keptAnchor θ.val) (fun θ i _ => request θ.val i) (fun θ => choose θ.val) (fun θ => effect θ.val)
    (fun θ h => (hEffect θ.val h).1) hMoment
  intro right θ t
  let u := cast (congrArg (fun q => StoppedMarkedTerm q d) θ.property) t
  have hCard : u.1.val.card = d := (Finset.mem_powersetCard.mp u.1.property).2
  have hEq : (fun i => nativeSourceCanonicalMode d u.1.val u.2 (Fin.cast θ.property i)) =
      nativeStoppedMarkedMode t.1.val t.2 :=
    funext (nativeSourceCanonicalMode_high_cast θ.property t)
  have hReplay := nativeSourceCanonicalReplay_le S reference right P C₀ d κ L modes code clip anchor θ.val baseline
    u.1.val hCard.le u.2 (effect θ.val) (fun h => (hEffect θ.val h).2) θ.property
    (hFit θ.val (sourceStoppedCanonicalTape u.1.val u.2)) hSecond (hReject θ.val)
  let side (mode : Fin (windows θ.val).before.length → Bool ⊕ SourceDefectFamily) :=
    nativeSourcePairedSideMass (effect θ.val)
      (nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ.val) (sourceFirstDecoder code)
        (fun i _ => request θ.val i) (choose θ.val) (zeroState P.n) (zeroState P.n) mode) right
  exact (congrArg side hEq).symm.trans_le hReplay

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
