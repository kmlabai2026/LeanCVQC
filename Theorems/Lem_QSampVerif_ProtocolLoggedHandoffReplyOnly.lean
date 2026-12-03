import Theorems.Lem_QSampVerif_ProtocolLoggedResourceBank
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The authenticated handoff can be compiled with all source coin cells
and early reports replaced by blanks. The original protected labels and
later private tape suffice for the same decoded resource roster. -/
theorem protocolLoggedResourceBank_replyOnly :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape privateTape keyTape maskTape : Str)
        (tr reportOnly : List (Str × Str)) (sourceRounds sourceBits boundary base ambient : ℕ) (log : RSPAttemptLog),
        let x := commonInput lam C
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        let plans := protocolRosterPlansFromTape lam C boundary tape
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
        let keys := (List.range total).map (mbqcTerminalKeyAt first copies (rspMBQCKeyList log m keyTape) maskTape V x tr)
        let perm := wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape))
        let prep := tup [rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape
          (V.view x privateTape reportOnly) plans log,unary total]
        sourceBits ≤ boundary → privateTape.drop sourceBits = tape.drop sourceBits →
        m ≤ log.retained.length → first+total ≤ tr.length → base+m ≤ ambient →
        reportOnly.length = tr.length →
        (∀ j ≥ sourceRounds, ((reportOnly.getD j ([],[])).2.take (V.msgBound x)).getD 0 false =
          ((tr.getD j ([],[])).2.take (V.msgBound x)).getD 0 false) →
        f (tup [perm,x,unary boundary,privateTape,unary base,prep]) =
          tup [perm,tup (preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
            (protocolPreparationRevealRows lam C boundary tape) copies keys)] := by
  obtain ⟨f,hf,hRun⟩ := protocolLoggedResourceBank_polytime
  refine ⟨f,hf,?_⟩
  intro V lam C tape privateTape keyTape maskTape tr reportOnly sourceRounds sourceBits boundary base ambient log
    x v plans copies m first total keys perm prep hBoundary hTape hKept hFull hFit hLength hRaw
  have hPlans : protocolRosterPlansFromTape lam C boundary privateTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits boundary privateTape tape hBoundary hTape
  have hReveal : protocolPreparationRevealRows lam C boundary privateTape =
      protocolPreparationRevealRows lam C boundary tape :=
    (protocolPreparationPrivateData_eq_of_drop lam C sourceBits boundary privateTape tape hBoundary hTape).2.1
  have hKeys := mbqcTerminalKeyLog_eq_of_sourceLog sourceRounds plans (rspMBQCKeyList log m keyTape) maskTape V x reportOnly tr hRaw
  have hCode := hRun V lam C privateTape keyTape maskTape perm reportOnly sourceRounds boundary base ambient log
  dsimp only at hCode
  rw [hPlans,hReveal] at hCode
  have hFull' : first+total ≤ reportOnly.length := hLength.symm ▸ hFull
  let roster (keys : List Str) := tup [perm,tup (preparationSelectedRosterBank v base
    (protocolPreparationJobs lam C) (protocolPreparationRevealRows lam C boundary tape) copies keys)]
  have hCompiled : f (tup [perm,x,unary boundary,privateTape,unary base,prep]) =
      roster ((List.range total).map (mbqcTerminalKeyAt first copies (rspMBQCKeyList log m keyTape) maskTape V x reportOnly)) :=
    hCode hKept hFull' hFit
  exact hCompiled.trans (congrArg roster hKeys)

end QSampVerif.HNTest.NativeMeasurement
