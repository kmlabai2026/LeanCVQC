import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceWitness
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedSelectedSupport
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord
open scoped Classical

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- Every selected pad table on a passing original raw graph path has
an original source witness with the same roster tape, checked Bell
assignment, and scored test outcomes. The exact physical path passes
with the new keys and sweep mask on those same raw replies. -/
theorem originalRSPGraphSelectedPad_realized {S : QFHEScheme} {I Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (p : RSPPublicSetup) [NeZero p.side] (P : Prover) (front : ClassicalVerifier) (x : Str) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (seed : Seed plans) (after : Str) (selected : I ↪ Rows plans)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns) (desired : I → ZMod 2 × ZMod 2) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let choice := rspIndexedChoice p.calibration p.modes.length p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let capRaw (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let prior := (nativeSourceProtectedLog p.modes.length N request label).withCheckedTags p.side marks tags
    mbqcPlanVertices plans ≤ (rspKeptIndices choice p.modes.length N).length →
    p.side*p.side ≤ (rspKeptIndices choice p.modes.length N).length →
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins capRaw i) →
    ∀ (a : Path P start (mbqcPlanEdgeRounds plans))
      (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum),
    let pass (s : Seed plans) :=
      let keys := List.ofFn s.1
      let mask := List.ofFn s.2
      validateCopies plans 0 keys mask front x (originalGraphSeedHistory P plans front x start a b keys mask) = true
    let pad := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a
    let publicRecord := mbqcOriginalRosterSeedPublicRecord P plans Ref front x start hCols a
    pass seed → ∃ (log : RSPAttemptLog) (w : Str × Transcript),
      let s := originalRSPGraphSeed plans log w.1 bits
      ProtocolSourceLogRealized S p cap (w.1.drop bits) log w ∧
      w.1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
      pass s ∧ pad s ∘ selected = desired ∧ publicRecord s = publicRecord seed ∧ log.retained.length = prior.retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length log = rspAttemptChecks p.calibration p.defect p.modes.length prior ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior ∧
      ∀ reply, rspTagReplyAccepted p.side log reply = rspTagReplyAccepted p.side prior reply := by
  intro N start bits choice request capRaw prior hSlots hTags hTest a b pass pad publicRecord hPass
  obtain ⟨seed',hPad,hPublic,hGuard⟩ := mbqcOriginalRosterSeed_replaceSelectedPads P plans Ref front x start hCols a b seed selected desired
  have hPassing : pass seed' := hGuard.mpr hPass
  obtain ⟨log,w,hReal,hSuffix,hSeed,hCount,hScore,hBell,hReplies⟩ :=
    originalRSPGraphSeed_realized p cap A hCode coins raw label marks tags plans seed' after hSlots hTags hTest
  have hReal' : ProtocolSourceLogRealized S p cap (w.1.drop bits) log w := hReal.2.1.symm ▸ hReal
  exact ⟨log,w,hReal',hSuffix,hSeed.symm ▸ hPassing,hSeed.symm ▸ hPad,hSeed.symm ▸ hPublic,hCount,hScore,hBell,hReplies⟩

end

end QSampVerif.HNTest.NativeMeasurement
