import Theorems.Lem_QSampVerif_ProtocolOriginalFourCommonPath

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- A pair of passing public Four paths supplies exactly the two
strict original transcript verdicts required by a later readout
comparison. Each path retains its own earlier disclosure history. -/
theorem originalRosterReadout_eq_of_sharedPasses {A : Type*}
    {v d bits base ambient source source' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    {front V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' jobs tapes' keys')
    (P : Prover) (x : Str) (pub : Transcript → Str) (representative left right : Transcript)
    (path : Path P (front.rounds x+1) (Cuts jobs d))
    (css : ∀ j : FourJobs jobs, AddSubgroup (Fin (originalRosterWidth jobs v j) → ZMod 2))
    (readL readR : Transcript → A)
    (hPublic : ∀ u w : Transcript, u.length = w.length → pub u = pub w)
    (hRepresentative : representative.length = front.rounds x+1)
    (hLeft : left.length = front.rounds x+1) (hRight : right.length = front.rounds x+1)
    (hCSSL : ∀ (j : FourJobs jobs) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hCSSR : ∀ (j : FourJobs jobs) (y : Fin 3 → Fin (originalRosterWidth jobs v j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π') y ↔
        supportedCSSReport (css j) y) :
    let start := front.rounds x+1
    let N := Cuts jobs d
    let q := originalRosterReadPath P pub start (V.msgBound x) representative path css
    q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) L.originalRosterKeyTape.2) →
    q.passes 0 N (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) →
    (∀ l r : Transcript, left <+: l → right <+: r → l.length = start+N → r.length = start+N →
      (∀ i : Fin (rounds jobs d), L.literalVerdicts (front := front) (V := V) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x r i.val = true) →
      readL l = readR r) →
    readL (adaptiveResourceHistory P pub start N path left) = readR (adaptiveResourceHistory P pub start N path right) := by
  intro start N q hPassL hPassR hRead
  let l := adaptiveResourceHistory P pub start N path left
  let r := adaptiveResourceHistory P pub start N path right
  have hLengthL : l.length = start+N := by simp only [l,adaptiveResourceHistory_length,hLeft,start]
  have hLengthR : r.length = start+N := by simp only [r,adaptiveResourceHistory_length,hRight,start]
  have hValidL := L.originalRosterLiteralVerdicts_of_sharedPath (front := front) (V := V)
    P pub x representative left path css hPublic (hRepresentative.trans hLeft.symm) hLeft hCSSL hPassL
  have hValidR := R.originalRosterLiteralVerdicts_of_sharedPath (front := front) (V := V)
    P pub x representative right path css hPublic (hRepresentative.trans hRight.symm) hRight hCSSR hPassR
  exact hRead l r (List.prefix_append _ _) (List.prefix_append _ _) hLengthL hLengthR hValidL hValidR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
