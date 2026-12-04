import Theorems.Lem_QSampVerif_NativeSourceCanonicalMinorityRemainder

set_option autoImplicit false
set_option maxRecDepth 11400
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

/-- The low-family payoffs on the supplied chronological schedule and
request. With too few kept positions the source score rejects them. -/
noncomputable def nativeSourceLowPayoffsAtRequest {rounds : ℕ}
    (S : QFHEScheme) (reference : Question 9) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9)
    (pick : ℕ → Bool) (request : ℕ → RSPAttemptRequest)
    (T : Finset (Fin modes.length)) (f : ↥T → SourceDefectFamily)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × (Bool → ℝ) :=
  let K := modes.length
  let windows := rspSourceKeepWindows pick K rounds
  let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
  let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor (nativeSourceWindowKeptAxes windows request)
  if hFull : windows.before.length = K then
    let paired := nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
      (fun i _ => request i) choose (zeroState P.n) (zeroState P.n)
      (fun i => nativeSourceCanonicalMode d T f (Fin.cast hFull i))
    (nativeSourceHistoryObservable P.n windows.before.length
      (fun h => effect (nativeSourceGroupedLog K request h))
      (nativeSourcePairedDensity P.n windows.before.length paired),
      fun right => nativeSourcePairedSideMass (nativeSourcePassEffect P.n K C₀ d request) paired right)
  else (0,fun _ => 0)

/-- Read one original setup's three low-family payoffs. -/
noncomputable def nativeSourceCanonicalLowPayoffs {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (T : Finset (Fin modes.length)) (f : ↥T → SourceDefectFamily)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × (Bool → ℝ) :=
  let coins := rspSourceSectionCoins setup cipher
  nativeSourceLowPayoffsAtRequest S reference P C₀ d κ L modes code anchor
    (rspIndexedChoice C₀ modes.length d coins) (rspIndexedRequest C₀ d modes coins) T f effect

/-- These three physical payoffs depend on the private setup through
the complete original chronological request and retained clock. -/
theorem nativeSourceCanonicalLowPayoffs_congr {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9)
    (left right : Fin rounds → RSPAttemptSetupCoins bits)
    (cipherLeft cipherRight : Fin rounds → RSPAttemptCipherCoins S κ L)
    (T : Finset (Fin modes.length)) (f : ↥T → SourceDefectFamily)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hPick : rspIndexedChoice C₀ modes.length d (rspSourceSectionCoins left cipherLeft) =
      rspIndexedChoice C₀ modes.length d (rspSourceSectionCoins right cipherRight))
    (hRequest : rspIndexedRequest C₀ d modes (rspSourceSectionCoins left cipherLeft) =
      rspIndexedRequest C₀ d modes (rspSourceSectionCoins right cipherRight)) :
    nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor left cipherLeft T f effect =
      nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor right cipherRight T f effect := by
  exact congrArg₂ (fun pick request => nativeSourceLowPayoffsAtRequest S reference P C₀ d κ L modes code anchor
    pick request T f effect) hPick hRequest

/-- Read the canonical payoffs through a complete original fixed clock
and its physically reindexed family mode. -/
theorem nativeSourceCanonicalLowPayoffs_atWindows {rounds bits : ℕ}
    (S : QFHEScheme) (reference : Question 9) (P : Prover) (C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9)
    (setup : Fin rounds → RSPAttemptSetupCoins bits) (cipher : Fin rounds → RSPAttemptCipherCoins S κ L)
    (T : Finset (Fin modes.length)) (f : ↥T → SourceDefectFamily)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let K := modes.length
    let coins := rspSourceSectionCoins setup cipher
    let request := rspIndexedRequest C₀ d modes coins
    ∀ (windows : RSPKeepWindows),
    rspSourceKeepWindows (rspIndexedChoice C₀ K d coins) K rounds = windows →
    ∀ (hLen : windows.before.length = K) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily),
    (∀ i, mode i = nativeSourceCanonicalMode d T f (Fin.cast hLen i)) →
    let keptAnchor := nativeSourceWindowKeptAnchor windows anchor
    let choose := nativeWindowChoice reference (sourceFirstDecoder code) keptAnchor (nativeSourceWindowKeptAxes windows request)
    let paired := nativeSourceMarkedPairWindows P S κ L windows keptAnchor (sourceFirstDecoder code)
      (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode
    nativeSourceCanonicalLowPayoffs S reference P C₀ d κ L modes code anchor setup cipher T f effect =
      (nativeSourceHistoryObservable P.n windows.before.length
        (fun h => effect (nativeSourceGroupedLog K request h)) (nativeSourcePairedDensity P.n windows.before.length paired),
        fun right => nativeSourcePairedSideMass (nativeSourcePassEffect P.n K C₀ d request) paired right) := by
  intro K coins request windows hWindows hLen mode hMode keptAnchor choose paired
  subst windows
  have hm := funext hMode
  unfold nativeSourceCanonicalLowPayoffs nativeSourceLowPayoffsAtRequest
  rw [dif_pos hLen]
  unfold paired
  rw [hm]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
