import Theorems.Lem_QSampVerif_RSPMBQCViewProgram
import Theorems.Lem_QSampVerif_RSPMBQCFrontAccept
import Theorems.Lem_QSampVerif_MBQCTerminalKeyBank

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord HNTest

theorem mbqcVerifierCopies_terminalRounds (v m start : ℕ) (plans : List MBQCCopyPlan) :
    (mbqcVerifierCopies v m start plans).map MBQCVerifierCopy.terminalRounds =
      (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.terminalRounds := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < plans.length := by simpa only [List.length_map,mbqcVerifierCopies_length] using hi
    simp only [List.getElem_map]
    rw [mbqcVerifierCopies_at _ _ _ _ _ h]
    rfl

namespace HNTest

/-- Produce the chronological copy layouts and their terminal Pauli keys
from the accepted preparation transcript. Later reports do not influence
any recorded key. -/
theorem rspAcceptedTerminalBank_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry : Str → Str} (hConfig : PolyTimeComputable config) (hGeometry : PolyTimeComputable geometry) :
    ∃ bank : Str → Str, PolyTimeComputable bank ∧
      ∀ (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (p : RSPPublicSetup) [NeZero p.side]
        (plans : List MBQCCopyPlan),
        let ds := plans.map MBQCCopyPlan.dimensions
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceRounds := 2*N+1
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let past := tr.take sourceRounds
        let raw := past.map fun row => row.2.take (V.msgBound x)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) tape raw
        let keys := rspMBQCKeyList log m (mbqcKeyTape tape sourceBits m)
        let mask := mbqcMaskTape tape sourceBits m
        let sizes := copies.map MBQCVerifierCopy.terminalRounds
        config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
        geometry x = tup (ds.map MBQCDimensions.code) →
        p.Valid → p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
          (sourceFirstDecoder p.evalCode) tape raw = true →
        first+sizes.sum ≤ tr.length →
        bank (V.view x tape tr) = tup [tup (copies.map MBQCVerifierCopy.code),
          tup ((List.range sizes.sum).map (mbqcTerminalKeyAt first copies keys mask V x tr))] := by
  obtain ⟨setup,hSetup,hs⟩ := rspPrivateSetupView_polytime hConfig
  obtain ⟨input,hInput,hi⟩ := rspMBQCViewInput_polytime hS hConfig hGeometry
  obtain ⟨sweep,hSweep,hw⟩ := rspPreparedMBQCInput_polytime hS hSetup
  obtain ⟨terminal,hTerminal,ht⟩ := mbqcTerminalKeyBank_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨counts,hCounts,hn⟩ := mbqcCopyTotals_polytime
  obtain ⟨number,hNumber,he⟩ := tupField_polytime (2 : Fin 4)
  obtain ⟨layout,hLayout,hl⟩ := tupField_polytime (1 : Fin 6)
  let replay := sweep ∘ input
  have hReplay : PolyTimeComputable replay := hSweep.comp hInput
  let size := number ∘ counts ∘ geometry ∘ common
  have hSize : PolyTimeComputable size := hNumber.comp (hCounts.comp (hGeometry.comp hCommon))
  let keys (w : Str) := terminal (tup [replay w,size w])
  have hKeys : PolyTimeComputable keys := hTerminal.comp (hReplay.tup2 hSize)
  refine ⟨fun w => tup [layout (replay w),keys w],(hLayout.comp hReplay).tup2 hKeys,?_⟩
  intro V x tape tr p hSide plans ds N sourceRounds sourceBits m first copies past raw log initial mask sizes
    hConfigEq hGeo hValid hModes hAccept hLength
  let w := V.view x tape tr
  let packet := mbqcSweepInput first copies initial mask w (mbqcPlanModeTable plans)
  have hSetupEq : setup (V.view x tape past) = p.encode := hs V x tape past p plans hConfigEq
  have hKept : p.modes.length ≤ log.retained.length :=
    (rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw hAccept).ge
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hM : m ≤ p.modes.length := by
    rw [hModes,rspPaddedModes_length,hArea]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  have hReplayEq : replay w = packet := by
    change sweep (input (V.view x tape tr)) = _
    rw [hi V x tape tr p plans hConfigEq hGeo]
    exact hw V x tape (mbqcKeyTape tape sourceBits m) mask tr sourceRounds first m p plans hSetupEq hValid hM hKept
  have hTotal : sizes = ds.map MBQCDimensions.terminalRounds := mbqcVerifierCopies_terminalRounds 0 0 sourceRounds plans
  have hSizeEq : size w = unary sizes.sum := by
    change number (counts (geometry (common w))) = _
    let messages := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
    rw [show common w = x from hc ![x,tape,messages],hGeo,hn,hTotal]
    exact he ![unary ((ds.map MBQCDimensions.vertices).sum),unary ((ds.map MBQCDimensions.edgeRounds).sum),
      unary ((ds.map MBQCDimensions.terminalRounds).sum),unary ((ds.map MBQCDimensions.coreWidth).sum)]
  have hLayoutEq : layout (replay w) = tup (copies.map MBQCVerifierCopy.code) := by
    rw [hReplayEq]
    exact hl ![unary first,tup (copies.map MBQCVerifierCopy.code),tup (initial.map word),mask,w,tup (mbqcPlanModeTable plans)]
  have hCopies : ∀ q ∈ copies, q.layout.firstRound+q.rounds ≤ first ∧
      q.layout.firstVertex+q.layout.columns*q.layout.rows ≤ initial.length := by
    intro q hq
    have h := mbqcVerifierCopies_bounded sourceRounds plans q hq
    exact ⟨h.2,by simpa only [initial,rspMBQCKeyList,List.length_map,List.length_range] using h.1⟩
  change tup [layout (replay w),terminal (tup [replay w,size w])] = _
  rw [hLayoutEq,hReplayEq,hSizeEq,ht first copies initial mask V x tape tr (mbqcPlanModeTable plans) hCopies hLength]

end HNTest

end QSampVerif
