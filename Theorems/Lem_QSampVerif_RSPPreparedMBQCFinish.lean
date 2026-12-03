import Theorems.Lem_QSampVerif_RSPPreparedMBQCInput
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts
import Theorems.Lem_QSampVerif_MBQCTerminalDispatch
import Theorems.Lem_QSampVerif_MBQCTrapSweep

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Replay the terminal pad update in the chronological output bank. The
first two bits are sent and the last two represent the resulting Pauli key. -/
theorem rspPreparedTerminalRecord_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let sizes := copies.map MBQCVerifierCopy.terminalRounds
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        first ≤ tr.length → tr.length-first < sizes.sum →
        ∃ (i : Fin copies.length) (row : ℕ),
          mbqcCopyAtRound sizes (tr.length-first) = (i.val,row) ∧
          let q := copies[i]
          let k := (q.layout.replay q.choice keys maskTape V x tr).outputKey q.layout.columns row
          f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
            List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
              [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨finish,hFinish,hf⟩ := mbqcTerminalRecord_polytime
  refine ⟨finish ∘ prepare,hFinish.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m copies first sizes past log keys hSetupEq hValid hM hKept hFirst hWithin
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
  rw [hp V x tape keyTape maskTape tr sourceRounds first m p plans hSetupEq hValid hM hKept]
  exact hf first copies keys maskTape V x tape tr (mbqcPlanModeTable plans) i row hFirst hIndexEq hCols hRowLt hPast hFit

/-- Recompute all private trap decisions from the original transcript after
the edge phase, including when terminal and authenticated reports follow it. -/
theorem rspPreparedTrapFlags_polytime {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (p : RSPPublicSetup) (plans : List MBQCCopyPlan),
        let m := mbqcPlanVertices plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let first := sourceRounds + mbqcPlanEdgeRounds plans
        let past := tr.take sourceRounds
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape (past.map fun row => row.2.take (V.msgBound x))
        let keys := rspMBQCKeyList log m keyTape
        setup (V.view x tape past) = p.encode → p.Valid → m ≤ p.modes.length → p.modes.length ≤ log.retained.length →
        (∀ q ∈ plans, q.Valid) → first ≤ tr.length →
        f (rspPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans) =
          copies.map (fun q => (q.layout.replay q.choice keys maskTape V x tr).accepts q.layout.columns) := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨check,hCheck,hc⟩ := mbqcTrapSweepChecks_polytime
  refine ⟨check ∘ prepare,hCheck.comp hPrepare,?_⟩
  intro V x tape keyTape maskTape tr sourceRounds p plans m copies first past log keys hSetupEq hValid hM hKept hPlan hFirst
  change check (prepare _) = _
  rw [hp V x tape keyTape maskTape tr sourceRounds first m p plans hSetupEq hValid hM hKept]
  apply hc first copies keys maskTape V x tape tr (mbqcPlanModeTable plans)
  · intro q hq r hR c hC
    exact mbqcVerifierCopies_modes sourceRounds plans hPlan q hq r hR c (by omega)
  · intro q hq
    exact ((mbqcVerifierCopies_bounded sourceRounds plans q hq).2).trans hFirst

end QSampVerif.HNTest
