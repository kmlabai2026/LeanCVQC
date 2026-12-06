import Theorems.Lem_QSampVerif_ProtocolOriginalFourPassingPair
import Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout
import Theorems.Lem_QSampVerif_ProtocolRetainedFourLeafWords

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original private-pad average compares the literal continuations
at equal kept root words. The completed physical path supplies all
original Four verdicts needed by the retained continuation comparison. -/
theorem originalRosterNativeReadout_eq_of_sharedPasses
    {v d bits base ambient source source' gates reports lam : ℕ} {C : TargetCircuit}
    {π π' : Equiv.Perm (Fin (3*7^v))} {tapes tapes' keys keys' : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' (protocolPreparationJobs lam C) tapes' keys')
    (P : Prover) (pub : Transcript → Str) (representative left right : Transcript) (leftTape rightTape : Str) :
    let x := commonInput lam C
    let jobs := protocolPreparationJobs lam C
    let start := front.rounds x+1
    let N := Cuts jobs d
    let endFour := start+N
    let literalFour := start+protocolFourDistillationRounds lam C
    let width := originalRosterWidth jobs v
    ∀ (path : Path P start N) (css : ∀ j : FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
    (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
    representative.length = start → left.length = start → right.length = start →
    rounds jobs d = protocolFourDistillationRounds lam C →
    L.originalWirePlacement = R.originalWirePlacement → π = π' →
    (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies d),
      L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
    L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
    (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π') y ↔
        supportedCSSReport (css j) y) →
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
    ((L.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq R.targetAcceptedLayout →
      ∀ l r : Transcript, left <+: l → right <+: r → l.length = literalFour → r.length = literalFour →
      (∀ i : Fin (rounds jobs d), L.literalVerdicts (front := front) (V := beforeCCZ) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := beforeCCZ) x r i.val = true) →
      protocolNativeRetainedFourOutput V lam C P literalFour leftTape l =
        protocolNativeRetainedFourOutput V lam C P literalFour rightTape r) →
    protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path left) =
      protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path right) := by
  intro x jobs start N endFour literalFour width path css hPub hRep hLenL hLenR hClock hPlace hPerm hLeaves hRoot
    hCSSL hCSSR packet hPassL hPassR hContinuation
  have hCount : rounds jobs d = N := originalRosterCount jobs d
  have hEnd : endFour = literalFour := congrArg (start+·) (hCount.symm.trans hClock)
  have hRetained := L.retainedFourBankEq_of_leafWords R hPlace hPerm hLeaves hRoot
  rw [hEnd]
  refine L.originalRosterReadout_eq_of_sharedPasses (front := front) (V := beforeCCZ) R
    P x pub representative left right path css (protocolNativeRetainedFourOutput V lam C P literalFour leftTape)
    (protocolNativeRetainedFourOutput V lam C P literalFour rightTape)
    hPub hRep hLenL hLenR hCSSL hCSSR hPassL hPassR ?_
  intro l r hPrefixL hPrefixR hL hR hVerdictL hVerdictR
  exact hContinuation hRetained l r hPrefixL hPrefixR (hL.trans hEnd) (hR.trans hEnd) hVerdictL hVerdictR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
