import Theorems.Lem_QSampVerif_NativeSourceCanonicalSlotPolicy
import Theorems.Lem_QSampVerif_NativeSourceUnretainedSlotBridge
import Theorems.Lem_QSampVerif_NativeSourceRealRetainedSlotBridge
import Theorems.Lem_QSampVerif_NativeSourceIdealRetainedSlotBridge
import Theorems.Lem_QSampVerif_NativeSourceMarkedRetainedSlotBridge

set_option autoImplicit false
set_option maxRecDepth 13200
set_option maxHeartbeats 5300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical Matrix MatrixOrder ComplexOrder BigOperators

/-- A positive side of a canonical stopped term on the full original
clock is bounded by its independently advised original raw history. -/
theorem nativeSourceCanonicalReplay_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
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
        (fun i _ => request i) choose (zeroState P.n) (zeroState P.n) mode) right ≤
      ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
        nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
          (nativeSourceHistoryInputs_ofAdvice S κ L setup tape a) := by
  intro A tape fixed coins pick windows request keptAnchor axes choose draw hFull mode hFit hTrial hReject
  let keep := fixed.retain S C₀ κ L d modes
  let rank := nativeSparseChartCount keep
  let policy := rspIndexedMarkedPolicy C₀ d modes coins tape
  let R := nativeSourcePositiveRetainedSlot P S κ L windows keptAnchor choose mode right
  have hLen : windows.tagged.length = rounds := by simp [windows,rspSourceKeepWindows_tagged]
  apply nativeSourcePositiveSideSlotBound_of_raw S reference right P C₀ d κ L modes code clip anchor setup tape baseline
    keptAnchor choose effect hContract mode hReject
  intro j h ψ
  let i := Fin.cast hLen j
  cases hTag : (windows.tagged.get j).2 with
  | false =>
    have hSecond : match request j.val with
      | .test trial => trial.second.answerBits ≤ clip
      | .prepare _ => True := by
      change (match rspIndexedRequest C₀ d modes coins j.val with
        | .test trial => trial.second.answerBits ≤ clip
        | .prepare _ => True)
      unfold rspIndexedRequest rspAttemptRequestAtCount
      by_cases hPrepare : rspChoosePreparation C₀ modes.length d (coins j.val).keep = true
      · rw [if_pos hPrepare]
        exact True.intro
      · rw [if_neg hPrepare]
        exact hTrial (coins j.val).test
    exact nativeSourceUnretainedSlotBridge S reference right P C₀ d κ L modes code clip anchor setup tape baseline
      R j hTag (hFit i) hSecond h ψ
  | true =>
    obtain ⟨W,hReq⟩ := nativeSourceClockTag_prepare C₀ d rounds modes coins j hTag
    let k : Fin windows.before.length := ⟨nativeSourceAttemptRank windows j.val,nativeSourceAttemptRank_lt_of_kept windows j hTag⟩
    let substitution (m : Bool ⊕ SourceDefectFamily) : SourceSubstitution SourceDefectFamily := match m with
      | .inl b => if b then .ideal else .real
      | .inr f => .paired f
    have hPolicy : policy j.val = substitution (mode k) :=
      fixed.sparseWindowCanonicalPolicy S C₀ d κ L modes T hT family rfl hFull j hTag
    have hRank : rank j.val = nativeSourceAttemptRank windows j.val :=
      fixed.sparseRank_eq_windowRank S C₀ d κ L modes i.val i.isLt.le
    have hClock : nativeSourceWindowKeptClock windows (nativeSourceAttemptRank windows j.val) = j.val :=
      nativeSourceWindowKeptClock_at pick modes.length rounds j hTag
    have hAxes : axes (rank j.val) h = W := by
      change sourceRequestAxes (request (nativeSourceWindowKeptClock windows (rank j.val))) = W
      rw [hRank,hClock]
      exact congrArg sourceRequestAxes hReq
    have hAnchor : keptAnchor (rank j.val) = anchor i := by
      change nativeSourceWindowKeptAnchor windows anchor (rank j.val) = anchor i
      rw [hRank]
      exact nativeSourceWindowKeptAnchor_at pick modes.length rounds anchor j hTag i.isLt
    cases hMode : mode k with
    | inl b =>
      cases b with
      | false =>
        have hReal : policy j.val = .real := hPolicy.trans (congrArg substitution hMode)
        exact nativeSourceRealRetainedSlotBridge S reference right P C₀ d κ L modes code clip anchor setup tape baseline
          keptAnchor axes mode j hTag W hMode hReq hReal (hFit i) h hAxes ψ
      | true =>
        have hIdeal : policy j.val = .ideal := hPolicy.trans (congrArg substitution hMode)
        exact nativeSourceIdealRetainedSlotBridge S reference right P C₀ d κ L modes code clip anchor setup tape baseline
          keptAnchor axes mode j hTag W hMode hReq hIdeal hAnchor h hAxes ψ
    | inr f =>
      have hPaired : policy j.val = .paired f := hPolicy.trans (congrArg substitution hMode)
      exact nativeSourceMarkedRetainedSlotBridge S reference right P C₀ d κ L modes code clip anchor setup tape baseline
        keptAnchor axes mode j hTag W f hMode hReq hPaired (hFit i) h hAxes hAnchor ψ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
