import Theorems.Lem_QSampVerif_CCZNativeRosterPlacement
import Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram
import Theorems.Lem_QSampVerif_ProtocolFourDistillationSizes

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- All the public inputs for placing one literal node command on the
original protocol core. The member table contains only masked selectors. -/
def cczNodeCommandInput (ambient gates reports base width : ℕ) (member : Fin 14 → Fin 3 → Bool)
    (roster : List Str) : Str :=
  tup [unary ambient,unary gates,unary reports,unary base,unary width,cczPublicMemberWord member,tup roster]

private theorem cczNodePlacedProgram_polytime {roles : ℕ}
    (q : ∀ {depth : ℕ}, CCZTreeNode depth → CCZPublicMembers depth → Fin roles ↪ CCZTreePacket depth)
    (G R : ℕ) (eval : ∀ {width ambient : ℕ}, (Fin roles × Fin width ↪ Fin ambient) → EvalCircuit)
    (fit : ∀ {width ambient : ℕ} (p : Fin roles × Fin width ↪ Fin ambient), (eval p).N ≤ ambient)
    (hRows : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient),
        (∀ p j, L.wire p j = place (.inr (node,p),j)) →
        f (tup [unary base,unary width,cczPublicMemberWord (member node),tup roster]) =
          packetRows (CCZTreeNode.placePackets (q node member) place))
    (hProgram : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (place : Fin roles × Fin width ↪ Fin ambient) (gates reports : ℕ),
        G*width ≤ gates → R*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows place,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (eval place) (fit place)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {depth width ambient base : ℕ} {roster : List Str}
        (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
        (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
        (gates reports : ℕ),
        (∀ p j, L.wire p j = place (.inr (node,p),j)) → G*width ≤ gates → R*width ≤ reports →
        let p := CCZTreeNode.placePackets (q node member) place
        f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
          NativeProgramEncoding.evalProgram ambient gates reports (eval p) (fit p) := by
  obtain ⟨rows,hRows,hR⟩ := hRows
  obtain ⟨program,hProgram,hP⟩ := hProgram
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let plan (w : Str) := tup [field 3 w,field 4 w,field 5 w,field 6 w]
  have hPlan : PolyTimeComputable plan := by
    apply tuple_polytime [field 3,field 4,field 5,field 6]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact hField _
  let fs := [field 0,field 1,field 2,rows ∘ plan,field 4]
  refine ⟨fun w => program (tup (fs.map fun f => f w)),hProgram.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hRows.comp hPlan
    · exact hField 4
  intro depth width ambient base roster L node member place gates reports hPlace hGate hReport p
  let members := cczPublicMemberWord (member node)
  let a : Fin 7 → Str := ![unary ambient,unary gates,unary reports,unary base,unary width,members,tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 7) : field j w = a j := hF j a
  have hPlan' : plan w = tup [unary base,unary width,members,tup roster] := by
    change tup [field 3 w,field 4 w,field 5 w,field 6 w] = _
    rw [hA,hA,hA,hA]
    rfl
  have hAt : rows (plan w) = packetRows p :=
    (congrArg rows hPlan').trans (hR L node member place hPlace)
  change program (tup [field 0 w,field 1 w,field 2 w,rows (plan w),field 4 w]) = _
  rw [hA,hA,hA,hA,hAt]
  exact hP p gates reports hGate hReport

theorem cczRosterOuterEncoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 177*width ≤ gates →
      let p := CCZTreeNode.placePackets (cczEncoderPacket node) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval p) le_rfl := by
  have hEncode : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (p : Fin 42 × Fin width ↪ Fin ambient) (gates reports : ℕ),
        177*width ≤ gates → 0*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows p,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterEncoderEval p) le_rfl := by
    obtain ⟨f,hf,h⟩ := nativeOuterEncoderProgram_polytime
    exact ⟨f,hf,fun p gates reports hg _ => h p gates reports hg⟩
  obtain ⟨f,hf,h⟩ := cczNodePlacedProgram_polytime (fun node _ => cczEncoderPacket node) 177 0
    (fun p => nativeOuterEncoderEval p) (fun _ => le_rfl) cczEncoderRosterRows_polytime hEncode
  exact ⟨f,hf,fun L node member place gates reports hPlace hGate => h L node member place gates reports hPlace hGate (by simp)⟩

theorem cczRosterSyndromeCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 195*width ≤ gates → 36*width ≤ reports →
      let p := CCZTreeNode.placePackets (node.syndromePacket member) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeSyndromeEval p) le_rfl := by
  apply cczNodePlacedProgram_polytime CCZTreeNode.syndromePacket 195 36
    (fun p => nativeSyndromeEval p) (fun _ => le_rfl) cczSyndromeRosterRows_polytime
  simpa only [nativeSyndromeGateWord_length] using nativeSyndromeProgram_polytime

theorem cczRosterOuterDecoderCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 177*width ≤ gates →
      let p := CCZTreeNode.placePackets (node.decoderInputPacket member) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval p) le_rfl := by
  have hDecode : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient : ℕ} (p : Fin 42 × Fin width ↪ Fin ambient) (gates reports : ℕ),
        177*width ≤ gates → 0*width ≤ reports →
        f (tup [unary ambient,unary gates,unary reports,packetRows p,unary width]) =
          NativeProgramEncoding.evalProgram ambient gates reports (nativeOuterDecoderEval p) le_rfl := by
    obtain ⟨f,hf,h⟩ := nativeOuterDecoderProgram_polytime
    exact ⟨f,hf,fun p gates reports hg _ => h p gates reports (by simpa only [outerDecoderWord_length] using hg)⟩
  obtain ⟨f,hf,h⟩ := cczNodePlacedProgram_polytime CCZTreeNode.decoderInputPacket 177 0
    (fun p => nativeOuterDecoderEval p) (fun _ => le_rfl) cczDecoderRosterRows_polytime hDecode
  exact ⟨f,hf,fun L node member place gates reports hPlace hGate => h L node member place gates reports hPlace hGate (by simp)⟩

theorem cczRosterDecoderBellCommand_polytime (i : Fin 11) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {depth width ambient base : ℕ} {roster : List Str}
      (L : CCZAcceptedNodeRoster width ambient roster base) (node : CCZTreeNode depth)
      (member : CCZPublicMembers depth) (place : CCZTreePacket depth × Fin width ↪ Fin ambient)
      (gates reports : ℕ),
      (∀ p j, L.wire p j = place (.inr (node,p),j)) → 2*width ≤ gates → 2*width ≤ reports →
      let p := CCZTreeNode.placePackets (cczDecoderBellPacket node member i) place
      f (cczNodeCommandInput ambient gates reports base width (member node) roster) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) p) le_rfl := by
  exact cczNodePlacedProgram_polytime (fun node member => cczDecoderBellPacket node member i) 2 2
    (fun p => nativeBellReadEval (pairs := 1) p) (fun _ => le_rfl) (cczDecoderBellRosterRows_polytime i)
    (nativeBellReadProgram_polytime 1)

/-- The shared interpreter capacity covers every syndrome packet and the
largest gate word of these native CCZ node commands. -/
theorem protocolCCZStaticSlots_fit (lam : ℕ) (C : TargetCircuit) :
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    195*(3*7^v) ≤ protocolFourGateSlots lam C ∧ 36*(3*7^v) ≤ protocolFourReportSlots lam C := by
  intro v
  exact ⟨le_rfl,Nat.mul_le_mul_right _ (by decide)⟩

end QSampVerif.TriorthogonalCCZ
