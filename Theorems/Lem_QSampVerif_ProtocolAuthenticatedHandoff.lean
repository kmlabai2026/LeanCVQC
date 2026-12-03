import Theorems.Lem_QSampVerif_ProtocolSelectedResourceHandoff
import Theorems.Lem_QSampVerif_ProtocolPrivatePermutationTable

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Exact physical addresses and private terminal keys reconstructed from the
accepted original preparation transcript. -/
def ProtocolAuthenticatedHandoffSpec (S : QFHEScheme)
    (config geometry offset physicalBase extract : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C (tape : Str) (tr : List (Str × Str))
    (p : RSPPublicSetup) [NeZero p.side] (base capacity : ℕ),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceRounds := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let first := sourceRounds+mbqcPlanEdgeRounds plans
    let copies := mbqcVerifierCopies 0 0 sourceRounds plans
    let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape sourceBits m)
    let masks := mbqcMaskTape tape sourceBits m
    let recorded := (List.range (copies.map MBQCVerifierCopy.terminalRounds).sum).map
      (mbqcTerminalKeyAt first copies keys masks V x tr)
    config (tup [x,tape]) = tup [p.encode,tup (plans.map MBQCCopyPlan.encode)] →
    geometry x = tup ((protocolPreparationGeometry lam C).map MBQCDimensions.code) →
    offset x = unary boundary → physicalBase x = unary base → base+m ≤ capacity →
    p.Valid → p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw = true →
    first+(copies.map MBQCVerifierCopy.terminalRounds).sum ≤ tr.length →
    extract (V.view x tape tr) = tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),
      tup (preparationSelectedRosterBank v base (protocolPreparationJobs lam C)
        (protocolPreparationRevealRows lam C boundary tape) copies recorded)]

/-- The accepted preparation prefix supplies the verifier's private
permutation and the ordered physical leaves with their actual Pauli keys.
The program receives the original clipped view and preserves the copy
addresses of that view's source and terminal phases. -/
theorem protocolAuthenticatedHandoff_polytime {S : QFHEScheme} (hS : S.Efficient)
    {config geometry offset physicalBase : Str → Str} (hConfig : PolyTimeComputable config)
    (hGeometry : PolyTimeComputable geometry) (hOffset : PolyTimeComputable offset)
    (hBase : PolyTimeComputable physicalBase) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase f := by
  obtain ⟨bank,hBank,hb⟩ := rspAcceptedTerminalBank_polytime hS hConfig hGeometry
  obtain ⟨select,hSelect,hs⟩ := protocolSelectedResourceHandoff_polytime
  obtain ⟨permutation,hPermutation,hp⟩ := protocolPrivatePermutationTable_polytime
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let first := offset ∘ field 0
  have hFirst : PolyTimeComputable first := hOffset.comp (hField 0)
  let base := physicalBase ∘ field 0
  have hPublicBase : PolyTimeComputable base := hBase.comp (hField 0)
  let permInput (w : Str) := tup [field 0 w,first w,field 1 w]
  have hPermInput : PolyTimeComputable permInput := by
    apply tuple_polytime [field 0,first,field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hField 1
  let args (w : Str) := tup [field 0 w,first w,field 1 w,base w,bank w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,first,field 1,base,bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hFirst
    · exact hField 1
    · exact hPublicBase
    · exact hBank
  refine ⟨fun w => tup [permutation (permInput w),select (args w)],(hPermutation.comp hPermInput).tup2 (hSelect.comp hArgs),?_⟩
  intro V lam C tape tr p hSide baseIndex capacity x μ v boundary plans N sourceRounds sourceBits m terminalFirst copies raw log keys masks recorded
    hConfigEq hGeo hOffsetEq hBaseEq hCapacity hValid hModes hAccepted hFull
  let w := V.view x tape tr
  let trans := tup (tr.flatMap fun row => [row.1.take (V.msgBound x),row.2.take (V.msgBound x)])
  have h0 : field 0 w = x := hF 0 ![x,tape,trans]
  have h1 : field 1 w = tape := hF 1 ![x,tape,trans]
  have hFirstEq : first w = unary boundary := (congrArg offset h0).trans hOffsetEq
  have hBaseValue : base w = unary baseIndex := (congrArg physicalBase h0).trans hBaseEq
  have hpGeo : geometry x = tup ((plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.code) := by
    rw [show plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C from
      protocolRosterPlansFromTape_geometry lam C boundary tape]
    exact hGeo
  let bankWord := tup [tup (copies.map MBQCVerifierCopy.code),tup recorded]
  have hBankEq : bank w = bankWord := hb V x tape tr p plans hConfigEq hpGeo hValid hModes hAccepted hFull
  have hArg : args w = tup [x,unary boundary,tape,unary baseIndex,bankWord] := by
    change tup [field 0 w,first w,field 1 w,base w,bank w] = _
    rw [h0,hFirstEq,h1,hBaseValue,hBankEq]
  have hPerm : permutation (permInput w) = wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)) := by
    change permutation (tup [field 0 w,first w,field 1 w]) = _
    rw [h0,hFirstEq,h1]
    exact hp lam C boundary tape
  have hKeyCount : (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ recorded.length := by
    simp only [recorded,List.length_map,List.length_range,le_refl]
  have hLeaf := hs lam C boundary tape baseIndex capacity sourceRounds recorded hCapacity hKeyCount
  change tup [permutation (permInput w),select (args w)] = _
  rw [hPerm,hArg]
  exact congrArg (fun leaves : Str => tup [wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape)),leaves]) hLeaf

end QSampVerif.HNTest
