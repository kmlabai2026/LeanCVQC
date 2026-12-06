import Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourPassesReadout
import Theorems.Lem_QSampVerif_ProtocolOriginalFourDisclosedRoster

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- Synchronized disclosed rosters use the same physical Four paths as
their front-cut charts, and their original later comparison receives both
strict verdicts under the corresponding disclosed roster. -/
theorem originalRosterReadout_eq_of_disclosedTransport
    {v d bits base ambient source sourceL sourceR gates reports lam : ℕ} {C : TargetCircuit}
    {π πL πR : Equiv.Perm (Fin (3*7^v))} {tapes tapesL tapesR keys keys' actualL actualR : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys)
    (R : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys')
    (A : FourRosterReplay v d bits base ambient sourceL gates reports πL (protocolPreparationJobs lam C) tapesL actualL)
    (B : FourRosterReplay v d bits base ambient sourceR gates reports πR (protocolPreparationJobs lam C) tapesR actualR)
    (hPermL : πL = π) (hPermR : πR = π)
    (hPlaceL : A.originalWirePlacement = L.originalWirePlacement)
    (hPlaceR : B.originalWirePlacement = R.originalWirePlacement)
    (hLeafL : A.originalLeafPads = L.originalLeafPads) (hLeafR : B.originalLeafPads = R.originalLeafPads)
    (hSecretL : A.originalJobSecret = L.originalJobSecret) (hSecretR : B.originalJobSecret = R.originalJobSecret)
    (hKeyL : A.originalRosterKeyTape = L.originalRosterKeyTape)
    (hKeyR : B.originalRosterKeyTape = R.originalRosterKeyTape)
    (P : Prover) (pub : Transcript → Str) (representative disclosedL disclosedR : Transcript)
    (leftTape rightTape : Str) :
    let x := commonInput lam C
    let jobs := protocolPreparationJobs lam C
    let start := front.rounds x+1
    let N := Cuts jobs d
    let endFour := start+N
    let literalFour := start+protocolFourDistillationRounds lam C
    let width := originalRosterWidth jobs v
    ∀ (path : Path P start N) (css : ∀ j : FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
    (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
    representative.length = start → disclosedL.length = start → disclosedR.length = start →
    rounds jobs d = protocolFourDistillationRounds lam C →
    (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies d),
      L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
    L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
    (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    (∀ (j : FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
    ((A.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq B.targetAcceptedLayout →
      ∀ l r : Transcript, disclosedL <+: l → disclosedR <+: r → l.length = literalFour → r.length = literalFour →
      (∀ i : Fin (rounds jobs d), A.literalVerdicts (front := front) (V := beforeCCZ) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), B.literalVerdicts (front := front) (V := beforeCCZ) x r i.val = true) →
      protocolNativeRetainedFourOutput V lam C P literalFour leftTape l =
        protocolNativeRetainedFourOutput V lam C P literalFour rightTape r) →
    protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path disclosedL) =
      protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path disclosedR) := by
  intro x jobs start N endFour literalFour width path css hPub hRep hDisclosedL hDisclosedR hClock hLeaf hRoot
    hCSSL hCSSR packet hPassL hPassR hContinuation
  have hPlace : A.originalWirePlacement = B.originalWirePlacement :=
    hPlaceL.trans ((L.originalRosterPublicGeometry_eq R rfl rfl).1.trans hPlaceR.symm)
  have hPads (j : Fin jobs.length) (hj : jobs[j] = .ccz) (i : Fin (jobs[j].realCopies d)) :
      A.originalLeafPads j i.val = B.originalLeafPads j i.val := by
    rw [hLeafL,hLeafR]
    exact hLeaf j hj i
  have hKeep : A.originalRosterKeyTape.1 = B.originalRosterKeyTape.1 := by rw [hKeyL,hKeyR,hRoot]
  refine A.originalRosterNativeReadout_eq_of_sharedPasses (front := front) (beforeCCZ := beforeCCZ) (V := V)
    (lam := lam) (C := C) B
    P pub representative disclosedL disclosedR leftTape rightTape path css hPub hRep hDisclosedL hDisclosedR
    hClock hPlace (hPermL.trans hPermR.symm) hPads hKeep ?_ ?_ ?_ ?_ hContinuation
  · intro j y
    rw [hSecretL,hPermL]
    exact hCSSL j y
  · intro j y
    rw [hSecretR,hPermR]
    exact hCSSR j y
  · simpa only [hKeyL] using hPassL
  · simpa only [hKeyR] using hPassR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
