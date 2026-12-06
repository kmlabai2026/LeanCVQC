import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceWitness

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass MBQCPadWord NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Choose simultaneously the original protected witnesses for every
analytic graph seed. All source score and Bell guards stay at the same
fixed original background along with the authenticated later tape. -/
theorem originalRSPGraphSeedFamily_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (after : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let choice := rspIndexedChoice p.calibration p.modes.length p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let capRaw (j : ℕ) := ((raw j).1.take cap,(raw j).2.take cap)
    let prior := (nativeSourceProtectedLog p.modes.length N request label).withCheckedTags p.side marks tags
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    mbqcPlanVertices plans ≤ (rspKeptIndices choice p.modes.length N).length →
    p.side*p.side ≤ (rspKeptIndices choice p.modes.length N).length →
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins capRaw i) →
    rspAttemptChecks p.calibration p.defect p.modes.length prior = true →
    ∃ (log : Seed plans → RSPAttemptLog) (w : Seed plans → Str × Transcript),
      ∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
        (w seed).1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
        originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧
        p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage p.side (log seed) = rspVerifierTagMessage p.side prior ∧
        ∀ reply, rspTagReplyAccepted p.side (log seed) reply = rspTagReplyAccepted p.side prior reply := by
  intro N choice request capRaw prior bits hSlots hTags hTest hScore
  let witness (seed : Seed plans) := originalRSPGraphSeed_realized p cap A hCode coins raw label marks tags
    plans seed after hSlots hTags hTest
  let log (seed : Seed plans) := Classical.choose (witness seed)
  let proof (seed : Seed plans) := Classical.choose_spec (witness seed)
  let w (seed : Seed plans) := Classical.choose (proof seed)
  refine ⟨log,w,fun seed => ?_⟩
  obtain ⟨hReal,hSuffix,hSeed,_,hChecked,hQuestion,hReplies⟩ := Classical.choose_spec (proof seed)
  have hReal' : ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) :=
    hReal.2.1.symm ▸ hReal
  have hPass : rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true := hChecked.trans hScore
  have hKeep : p.modes.length ≤ (log seed).retained.length := by
    have h := hPass
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  exact ⟨hReal',hSuffix,hSeed,hKeep,hPass,hQuestion,hReplies⟩

end

end QSampVerif.HNTest.NativeMeasurement
