import Theorems.Lem_QSampVerif_RSPLoggedPreparedMBQCInput
import Theorems.Lem_QSampVerif_RSPPreparedMBQCFinish
import Theorems.Lem_QSampVerif_RSPPreparedMBQCSweep

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Compile the original edge message using protected grouped labels
and the exact clipped prefix of the continuation. -/
theorem rspLoggedSweepNext_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let sizes := copies.map MBQCVerifierCopy.rounds
        let keys := rspMBQCKeyList log m keyTape
        ∀ (i : Fin copies.length) (e : BrickworkEdge),
          m ≤ log.retained.length → (∀ q ∈ plans, q.Valid) → sourceRounds ≤ tr.length →
          (mbqcCopyAtRound sizes (tr.length-sourceRounds)).1 = i.val →
          (brickworkEdges copies[i].layout.rows copies[i].layout.columns)[(mbqcCopyAtRound sizes (tr.length-sourceRounds)).2]? = some e →
          f (rspLoggedPreparedMBQCInput sourceRounds sourceRounds m keyTape maskTape (V.view x tape tr) plans log) =
            (copies[i].layout.replay copies[i].choice keys maskTape V x tr).edgeMessage e := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspLoggedPreparedMBQCInput_polytime
  obtain ⟨run,hRun,hr⟩ := mbqcSweepNext_polytime
  refine ⟨run ∘ prepare,hRun.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds plans log m cs sizes ks i e hKept hPlan hFirst hIndex hAt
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
  rw [hp V x tape keyTape maskTape tr sourceRounds sourceRounds m plans log hKept]
  exact hr sourceRounds cs ks maskTape V x tape tr (mbqcPlanModeTable plans) i e hFirst hIndex hStart hAt hLen hModesEq

/-- Compile the final native downgrade and its new pad from the logged
input keys and the actual preceding edge records. -/
theorem rspLoggedTerminalRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let sizes := copies.map MBQCVerifierCopy.terminalRounds
        let keys := rspMBQCKeyList log m keyTape
        m ≤ log.retained.length → first ≤ tr.length → tr.length-first < sizes.sum →
        ∃ (i : Fin copies.length) (row : ℕ),
          mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) ∧
          let q := copies[i]
          let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
          f (rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log) =
            List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
              [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspLoggedPreparedMBQCInput_polytime
  obtain ⟨finish,hFinish,hf⟩ := mbqcTerminalRecord_polytime
  refine ⟨finish ∘ prepare,hFinish.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds plans log m copies first sizes keys hKept hFirst hWithin
  obtain ⟨j,hIndex,hRow⟩ := mbqcCopyAtRound_within hWithin
  let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
  let row := (mbqcCopyAtRound sizes (tr.length-first)).2
  have hIndexEq : mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) := Prod.ext hIndex rfl
  let q := copies[i]
  have hRowBound : row < q.terminalRounds := by
    change (mbqcCopyAtRound sizes (tr.length-first)).2 < (copies[i.val]'i.isLt).terminalRounds
    change (mbqcCopyAtRound sizes (tr.length-first)).2 < (copies.map MBQCVerifierCopy.terminalRounds)[j.val]'j.isLt at hRow
    rwa [List.getElem_map] at hRow
  have hCols : 0 < q.layout.columns := by
    by_contra! h
    simp [MBQCVerifierCopy.terminalRounds,show q.layout.columns = 0 by omega] at hRowBound
  have hRowLt : row < q.layout.rows := by
    simpa only [MBQCVerifierCopy.terminalRounds,if_pos hCols] using hRowBound
  have hq : q ∈ copies := List.getElem_mem i.isLt
  obtain ⟨hKeys,hPast⟩ := mbqcVerifierCopies_bounded sourceRounds plans q hq
  have hK : keys.length = m := by simp [keys,rspMBQCKeyList]
  have hFit : q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ keys.length := by
    rw [hK]
    exact hKeys
  refine ⟨i,row,hIndexEq,?_⟩
  change finish (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds first m plans log hKept]
  exact hf first copies keys maskTape V x tape tr (mbqcPlanModeTable plans) i row hFirst hIndexEq hCols hRowLt hPast hFit

/-- The private trap decision after the logged source is the same
brickwork replay on the later, actual clipped measurement records. -/
theorem rspLoggedTrapFlags_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let keys := rspMBQCKeyList log m keyTape
        m ≤ log.retained.length → (∀ q ∈ plans, q.Valid) → first ≤ tr.length →
        f (rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log) =
          copies.map (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns) := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspLoggedPreparedMBQCInput_polytime
  obtain ⟨check,hCheck,hc⟩ := mbqcTrapSweepChecks_polytime
  refine ⟨check ∘ prepare,hCheck.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds plans log m copies first keys hKept hPlan hFirst
  change check (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds first m plans log hKept]
  apply hc first copies keys maskTape V x tape tr (mbqcPlanModeTable plans)
  · intro q hq r hR c hC
    exact mbqcVerifierCopies_modes sourceRounds plans hPlan q hq r hR c (by omega)
  · intro q hq
    exact ((mbqcVerifierCopies_bounded sourceRounds plans q hq).2).trans hFirst

end QSampVerif.HNTest
