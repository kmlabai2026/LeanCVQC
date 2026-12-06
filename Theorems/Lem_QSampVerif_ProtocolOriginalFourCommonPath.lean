import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterReadPath

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier

private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- A passing raw Four path in a public packet chart gives the actual
strict verdicts on any matching disclosure prefix of the original verifier. -/
theorem originalRosterLiteralVerdicts_of_sharedPath
    {v d bits base ambient sourceRounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str} {front V : ClassicalVerifier}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (P : Prover) (pub : Transcript → Str) (x : Str) (representative disclosed : Transcript)
    (a : Path P (front.rounds x+1) (Cuts jobs d))
    (css : ∀ j : Fin (fourPreparationJobIndices jobs).length, AddSubgroup (Fin (originalRosterWidth jobs v j) → ZMod 2))
    (hPublic : ∀ u w : Transcript, u.length = w.length → pub u = pub w)
    (hLength : representative.length = disclosed.length) (hDisclosed : disclosed.length = front.rounds x+1)
    (hCSS : ∀ (j : Fin (fourPreparationJobIndices jobs).length) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hPass : (originalRosterReadPath P pub (front.rounds x+1) (V.msgBound x) representative a css).passes 0
      (Cuts jobs d) (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2)) :
    let tr := adaptiveResourceHistory P pub (front.rounds x+1) (Cuts jobs d) a disclosed
    ∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr i.val = true := by
  intro tr i
  have hEq := originalRosterReadPath_eq_of_length P pub pub (front.rounds x+1) (V.msgBound x)
    representative disclosed a css hLength hPublic
  rw [hEq] at hPass
  exact (R.originalRosterReadPath_passes (front := front) (Vfy := V) P pub x disclosed a css hCSS hDisclosed).mp
    hPass (Fin.cast (originalRosterCount jobs d) i)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
