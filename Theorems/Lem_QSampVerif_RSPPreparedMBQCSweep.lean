import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Once the source has the required retained prefix, run a literal MBQC
message on the same clipped verifier view and from the same private plan.
The retained descriptions are recovered from the actual encrypted replies. -/
theorem rspPreparedSweepNext_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let sizes := copies.map MBQCVerifierCopy.rounds
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        ∀ (i : Fin copies.length) (e : BrickworkEdge),
          setup (V.view x tape past) = p.encode → p.Valid → p.modes.length ≤ log.retained.length →
          p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
          (∀ q ∈ plans, q.Valid) → sourceRounds ≤ tr.length →
          (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val →
          (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e →
          f (rspPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape (V.view x tape tr) plans) =
            (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨run,hRun,hr⟩ := mbqcSweepNext_polytime
  refine ⟨run ∘ prepare,hRun.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m cs sizes past log ks i e hSetupEq hValid hKept hSetupModes hPlan hFirst hIndex hAt
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hm : m ≤ p.modes.length := by
    rw [hSetupModes,rspPaddedModes_length,hArea]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  let q := cs[i]
  have hq : q ∈ cs := List.getElem_mem i.isLt
  have hLen : q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ ks.length := by
    have hK : ks.length = m := by simp [ks,rspMBQCKeyList]
    rw [hK]
    exact (mbqcVerifierCopies_bounded sourceRounds plans q hq).1
  have hModesEq (r : ℕ) (hR : r < q.layout.rows) (c : ℕ) (hC : c+1 < q.layout.columns) :
      ∃ h : MBQCCopyLayout.vertexIndex q.layout.rows r c q.layout.firstVertex < (mbqcPlanModeTable plans).length,
        (mbqcPlanModeTable plans)[MBQCCopyLayout.vertexIndex q.layout.rows r c q.layout.firstVertex] =
          List.ofFn (q.choice.mode r c).bits :=
    mbqcVerifierCopies_modes sourceRounds plans hPlan q hq r hR c (by omega)
  have hDuration : (sizes.take i.val).sum = mbqcPlanEdgeRounds (plans.take i.val) := by
    dsimp only [sizes,cs,mbqcPlanEdgeRounds]
    rw [mbqcVerifierCopies_orderedRounds]
    simp only [List.map_take]
  have hStart : q.layout.firstRound = sourceRounds + (sizes.take i.val).sum := by
    dsimp only [q,cs]
    rw [mbqcVerifierCopies_at_zero,hDuration]
  change run (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds sourceRounds m p plans hSetupEq hValid hm hKept]
  exact hr sourceRounds cs ks maskTape V x tape tr (mbqcPlanModeTable plans) i e hFirst hIndex hStart hAt hLen hModesEq

end QSampVerif.HNTest
