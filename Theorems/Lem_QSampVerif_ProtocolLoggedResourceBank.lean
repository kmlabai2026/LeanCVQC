import Theorems.Lem_QSampVerif_RSPLoggedTerminalBank
import Theorems.Lem_QSampVerif_ProtocolSelectedResourceHandoff

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord UnaryTupleArithmetic
attribute [local irreducible] protocolScale

/-- The logged preparation handoff returns the original authenticated
roster from the grouped source, the measured continuation, and the
unchanged private reveal tape. -/
theorem protocolLoggedResourceBank_polytime :
    ∃ bank : Str → Str, PolyTimeComputable bank ∧
      ∀ (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape keyTape maskTape perm : Str) (tr : List (Str × Str))
        (sourceRounds boundary base n : ℕ) (log : RSPAttemptLog),
        let x := commonInput lam C
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        let plans := protocolRosterPlansFromTape lam C boundary tape
        let jobs := protocolPreparationJobs lam C
        let reveals := protocolPreparationRevealRows lam C boundary tape
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let initial := rspMBQCKeyList log m keyTape
        let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
        let keys := (List.range total).map (mbqcTerminalKeyAt first copies initial maskTape V x tr)
        m ≤ log.retained.length → first+total ≤ tr.length → base+m ≤ n →
        let prepared := tup [rspLoggedPreparedMBQCInput sourceRounds first m keyTape maskTape (V.view x tape tr) plans log,unary total]
        bank (tup [perm,x,unary boundary,tape,unary base,prepared]) =
          tup [perm,tup (preparationSelectedRosterBank v base jobs reveals copies keys)] := by
  obtain ⟨preparation,hPreparation,hp⟩ := rspLoggedTerminalBank_polytime
  obtain ⟨roster,hRoster,hr⟩ := protocolSelectedResourceHandoff_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let args (w : Str) := tup [field 1 w,field 2 w,field 3 w,field 4 w,preparation (field 5 w)]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 1,field 2,field 3,field 4,preparation ∘ field 5]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hPreparation.comp (hField _)
  refine ⟨fun w => tup [field 0 w,roster (args w)],(hField 0).tup2 (hRoster.comp hArgs),?_⟩
  intro V lam C tape keyTape maskTape perm tr sourceRounds boundary base n log x v plans jobs reveals m first copies initial total keys
    hKept hComplete hData prepared
  let fields : Fin 6 → Str := ![perm,x,unary boundary,tape,unary base,prepared]
  let w := tup (List.ofFn fields)
  have hAt (j : Fin 6) : field j w = fields j := hF j fields
  have hTable : preparation prepared = tup [tup (copies.map MBQCVerifierCopy.code),tup keys] :=
    hp V x tape keyTape maskTape tr sourceRounds plans log hKept hComplete
  have hKeys : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length := by
    simp [keys,total]
  change tup [field 0 w,roster (args w)] = _
  simp only [args,hAt]
  change tup [perm,roster (tup [x,unary boundary,tape,unary base,preparation prepared])] = _
  rw [hTable,hr lam C boundary tape base n sourceRounds keys hData hKeys]

end QSampVerif.HNTest.NativeMeasurement
