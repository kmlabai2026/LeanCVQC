import Theorems.Lem_QSampVerif_RSPLoggedPreparedMBQCInput
import Theorems.Lem_QSampVerif_MBQCTerminalKeyBank
import Theorems.Lem_QSampVerif_MBQCVerifierPlanFacts

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord

/-- Generate the exact selected-resource input table from the logged
source and later raw terminal reports, with no source decryption. -/
theorem rspLoggedTerminalBank_polytime :
    ∃ bank : Str → Str, PolyTimeComputable bank ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (tr : List (Str × Str))
        (sourceRounds : ℕ) (plans : List MBQCCopyPlan) (log : RSPAttemptLog),
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let initial := rspMBQCKeyList log m keyTape
        let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
        m ≤ log.retained.length → first+total ≤ tr.length →
        bank (tup [rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log,unary total]) =
          tup [tup (copies.map MBQCVerifierCopy.code),
            tup ((List.range total).map (mbqcTerminalKeyAt first copies initial maskTape V x tr))] := by
  obtain ⟨prepare,hPrepare,hp⟩ := rspLoggedPreparedMBQCInput_polytime
  obtain ⟨terminal,hTerminal,ht⟩ := mbqcTerminalKeyBank_polytime
  obtain ⟨layout,hLayout,hl⟩ := tupField_polytime (1 : Fin 6)
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let replay := prepare ∘ field 0
  let keys (w : Str) := terminal (tup [replay w,field 1 w])
  have hReplay : PolyTimeComputable replay := hPrepare.comp (hField 0)
  refine ⟨fun w => tup [layout (replay w),keys w],
    (hLayout.comp hReplay).tup2 (hTerminal.comp (hReplay.tup2 (hField 1))),?_⟩
  intro V x tape keyTape maskTape tr sourceRounds plans log m first copies initial total hKeep hLength
  let view := V.view x tape tr
  let logged := rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape view plans log
  let w := tup [logged,unary total]
  let packet := mbqcSweepInput first copies initial maskTape view (mbqcPlanModeTable plans)
  have hReplayEq : replay w = packet := by
    change prepare (field 0 w) = _
    rw [show field 0 w = logged from hF 0 ![logged,unary total]]
    exact hp V x tape keyTape maskTape tr sourceRounds first m plans log hKeep
  have hLayoutEq : layout (replay w) = tup (copies.map MBQCVerifierCopy.code) := by
    rw [hReplayEq]
    exact hl ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (initial.map word),maskTape,view,tup (mbqcPlanModeTable plans)]
  have hCopies : ∀ q ∈ copies, q.layout.firstRound+q.rounds ≤ first ∧
      q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ initial.length := by
    intro q hq
    have hBound := mbqcVerifierCopies_bounded sourceRounds plans q hq
    exact ⟨hBound.2,by simpa only [initial,rspMBQCKeyList,List.length_map,List.length_range] using hBound.1⟩
  change tup [layout (replay w),terminal (tup [replay w,field 1 w])] = _
  rw [hLayoutEq,hReplayEq,show field 1 w = unary total from hF 1 ![logged,unary total],
    ht first copies initial maskTape V x tape tr (mbqcPlanModeTable plans) hCopies hLength]

end QSampVerif.HNTest
