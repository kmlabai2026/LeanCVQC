import Theorems.Lem_QSampVerif_ProtocolTargetPreparedPackets
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open Distillation

noncomputable section

/-- The initial packet at every realified work wire comes from the
corresponding zero job in the unchanged public preparation roster. -/
theorem targetInitialRosterJob (lam : ℕ) (C : TargetCircuit)
    (i : Fin (ambientWidth C.n (targetTicketBits lam C))) :
    (protocolPreparationJobs lam C)[i.val]? = some .zero := by
  unfold protocolPreparationJobs preparationJobs
  rw [List.getElem?_append_left (by simp [i.isLt])]
  simp [i.isLt]

/-- Initialize all live target wire records in physical wire order,
including the realification and ticket work wires. -/
theorem targetInitialLiveRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan} (lam : ℕ) (C : TargetCircuit)
      (L : Fin (ambientWidth C.n (targetTicketBits lam C)) → PreparationLeafPlacement .zero v base ambient sourceRounds plans)
      (keys roster : List Str) (height : ℕ)
      (hLeaf : ∀ i, 0 < (L i).selected.length),
      (∀ i, 4^height ≤ (L i).selected.length) →
      (∀ i (j : Fin (L i).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
        ((L i).copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      (∀ i, roster[i.val]? = some (distillationKeyRecords ((L i).distillationBank keys))) →
      f (tup [tup [unary (3*7^v),unary (4^height),tup roster],unary (ambientWidth C.n (targetTicketBits lam C))]) =
        tup (List.ofFn fun i => targetPreparedPacketRecord (L i) keys height (hLeaf i) ⟨0,by decide⟩) := by
  obtain ⟨packet,hPacket,h⟩ := targetPreparedPacket_polytime .zero
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose header hHeader hH using (fun j : Fin 3 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let fs := [header 0 ∘ pair 0,header 1 ∘ pair 0,pair 1,zero,header 2 ∘ pair 0]
  let args (w : Str) := tup (fs.map fun f => f w)
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime fs
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hZero | exact hPair _ | exact (hHeader _).comp (hPair 0)
  let row := selfDelim ∘ packet ∘ args
  have hRow : PolyTimeComputable row := StringTransducers.selfDelim_polytime.comp (hPacket.comp hArgs)
  obtain ⟨f,hf,hr⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨f,hf,?_⟩
  intro v base ambient sourceRounds plans lam C L keys roster height hLeaf hFit hWidths hDigits hRoster
  let hdr := tup [unary (3*7^v),unary (4^height),tup roster]
  let n := ambientWidth C.n (targetTicketBits lam C)
  let records (i : Fin n) := targetPreparedPacketRecord (L i) keys height (hLeaf i) ⟨0,by decide⟩
  change f (tup [hdr,unary n]) = tup (List.ofFn records)
  rw [hr]
  have hAt (i : Fin n) : row (tup [hdr,unary i.val]) = selfDelim (records i) := by
    let w := tup [hdr,unary i.val]
    have hHead : pair 0 w = hdr := hP 0 ![hdr,unary i.val]
    have hOrdinal : pair 1 w = unary i.val := hP 1 ![hdr,unary i.val]
    have hB (j : Fin 3) : header j hdr = (![unary (3*7^v),unary (4^height),tup roster] : Fin 3 → Str) j :=
      hH j ![unary (3*7^v),unary (4^height),tup roster]
    have hEmpty : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    have hi : i.val < roster.length := List.getElem?_eq_some_iff.mp (hRoster i) |>.choose
    have hAtRoster := (List.getElem?_eq_some_iff.mp (hRoster i)).choose_spec
    change selfDelim (packet (tup [header 0 (pair 0 w),header 1 (pair 0 w),pair 1 w,zero w,header 2 (pair 0 w)])) = _
    rw [hHead,hOrdinal,hEmpty,hB,hB,hB]
    exact congrArg selfDelim (h (L i) keys roster height i.val ⟨0,by decide⟩ hi
      (hLeaf i) (hFit i) (hWidths i) hDigits hAtRoster)
  change (List.range n).flatMap (fun i => row (tup [hdr,unary i])) = (List.ofFn records).flatMap selfDelim
  have hRange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_range,List.getElem_map,List.getElem_finRange]
      rfl
  rw [hRange, List.ofFn_eq_map, List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr (fun i _ => hAt i)

/-- Extract both retained H-resource endpoints for a literal H
instruction. The first endpoint is read together with the current live
packet. The second endpoint becomes the new live packet if that read passes. -/
theorem targetHadamardPreparedPackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
      (wire : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
      (keys roster : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length),
      (compiledTargetWord lam C)[i] = .h wire →
      4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
        (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
      f (tup [commonInput lam C,unary i.val,unary (3*7^v),unary (4^height),tup roster]) =
        tup (List.ofFn (targetPreparedPacketRecord L keys height hLeaf)) := by
  obtain ⟨packet,hPacket,h⟩ := targetPreparedPacket_polytime .hadamard
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨job,hJob,hj⟩ := tupField_polytime (1 : Fin 2)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let ordinal (w : Str) := job (schedule (tup [field 0 w,field 1 w]))
  have hOrdinal : PolyTimeComputable ordinal := hJob.comp (hSchedule.comp ((hField 0).tup2 (hField 1)))
  let rowCode (r : Fin PreparationTreeKind.hadamard.logicalWires) :=
    StringTransducers.rewriteBits (unary r.val) [] (fun _ => [])
  let fs (r : Fin PreparationTreeKind.hadamard.logicalWires) := [field 2,field 3,ordinal,rowCode r,field 4]
  let row (r : Fin PreparationTreeKind.hadamard.logicalWires) (w : Str) := packet (tup ((fs r).map fun f => f w))
  have hRow (r : Fin PreparationTreeKind.hadamard.logicalWires) : PolyTimeComputable (row r) := by
    apply hPacket.comp
    apply tuple_polytime (fs r)
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact hOrdinal | exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup ((List.ofFn row).map fun f => f w),tuple_polytime (List.ofFn row) ?_,?_⟩
  · intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hRow r
  intro v base ambient sourceRounds plans lam C i q L keys roster height hLeaf hInstruction hFit hWidths hDigits hRoster
  let a : Fin 5 → Str := ![commonInput lam C,unary i.val,unary (3*7^v),unary (4^height),tup roster]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  let index := targetInstructionRosterBase lam C i.val
  have ho : ordinal w = unary index := by
    change job (schedule (tup [field 0 w,field 1 w])) = _
    rw [hA,hA]
    exact (congrArg job (hs lam C i q hInstruction)).trans (hj ![unary q.val,unary index])
  have hAt (r : Fin PreparationTreeKind.hadamard.logicalWires) :
      row r w = targetPreparedPacketRecord L keys height hLeaf r := by
    have hr : rowCode r w = unary r.val := by simp [rowCode,StringTransducers.rewriteBits]
    have hi : index < roster.length := (List.getElem?_eq_some_iff.mp hRoster).choose
    have hAtRoster := (List.getElem?_eq_some_iff.mp hRoster).choose_spec
    change packet (tup [field 2 w,field 3 w,ordinal w,rowCode r w,field 4 w]) = _
    rw [hA,hA,ho,hr,hA]
    exact h L keys roster height index r hi hLeaf hFit hWidths hDigits hAtRoster
  change tup ((List.ofFn row).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

end
end QSampVerif
