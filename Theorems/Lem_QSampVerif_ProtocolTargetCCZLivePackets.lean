import Theorems.Lem_QSampVerif_ProtocolTargetCCZOperands
import Theorems.Lem_QSampVerif_NativePacketPadStore

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- Read the three current Section 11 packets in compiled operand order
and pass the completed Section 10 resource state through unchanged. -/
theorem targetCCZLivePackets_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length)
      (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
      (retained : Str) (hLive : ∀ r, (operands r).val < live.length),
      (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2) →
      f (tup [commonInput lam C,unary i.val,tup live,retained]) =
        tup [wireList (List.ofFn operands),unary (targetInstructionRosterBase lam C i.val),
          tup (List.ofFn fun r => live[(operands r).val]'(hLive r)),retained] := by
  obtain ⟨operands,hOperands,hs⟩ := targetInstructionOperands_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  choose select hSelect hS using (fun j : Fin 2 => tupField_polytime j)
  choose wire hWire hW using (fun j : Fin 3 => tupField_polytime j)
  let schedule (w : Str) := operands (tup [field 0 w,field 1 w])
  have hSchedule : PolyTimeComputable schedule := hOperands.comp ((hField 0).tup2 (hField 1))
  let wires := select 0 ∘ schedule
  let index := select 1 ∘ schedule
  have hWires : PolyTimeComputable wires := (hSelect 0).comp hSchedule
  have hIndex : PolyTimeComputable index := (hSelect 1).comp hSchedule
  let packet (r : Fin 3) (w : Str) := lookup (tup [wire r (wires w),field 2 w])
  have hPacket (r : Fin 3) : PolyTimeComputable (packet r) :=
    hLookup.comp (((hWire r).comp hWires).tup2 (hField 2))
  let bank (w : Str) := tup ((List.ofFn packet).map fun f => f w)
  have hBank : PolyTimeComputable bank := by
    apply tuple_polytime (List.ofFn packet)
    intro f hf
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket r
  let fs := [wires,index,bank,field 3]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWires
    · exact hIndex
    · exact hBank
    · exact hField 3
  intro lam C i ops live retained hLive hGate
  let a : Fin 4 → Str := ![commonInput lam C,unary i.val,tup live,retained]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : field j w = a j := hF j a
  let operandWord := wireList (List.ofFn ops)
  let address := unary (targetInstructionRosterBase lam C i.val)
  have hSchedule' : schedule w = tup [operandWord,address] := by
    change operands (tup [field 0 w,field 1 w]) = _
    rw [hA,hA]
    change operands (tup [commonInput lam C,unary i.val]) = _
    rw [hs lam C i,hGate]
    rfl
  have hWires' : wires w = operandWord := (congrArg (select 0) hSchedule').trans (hS 0 ![operandWord,address])
  have hIndex' : index w = address := (congrArg (select 1) hSchedule').trans (hS 1 ![operandWord,address])
  have hAt (r : Fin 3) : packet r w = live[(ops r).val]'(hLive r) := by
    have hWord : operandWord = tup (List.ofFn fun j => unary (ops j).val) := by
      simp only [operandWord,wireList,List.map_ofFn,Function.comp_def]
    change lookup (tup [wire r (wires w),field 2 w]) = _
    rw [hWires',hWord,hW,show field 2 w = tup live from hA 2,hl _ _ (hLive r)]
  have hBank' : bank w = tup (List.ofFn fun r => live[(ops r).val]'(hLive r)) := by
    simp only [bank,List.map_ofFn,Function.comp_def,hAt]
  change tup [wires w,index w,bank w,field 3 w] = _
  rw [hWires',hIndex',hBank',hA 3]
  rfl

/-- Install the completed CCZ output packets in their logical wire slots.
The entire record changes, including its physical address. -/
def targetCCZLiveUpdate {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str) (live : List Str) : List Str :=
  nativePadStoreWrite (fun r => (operands r).val) outputs live

/-- Accept the same operand word emitted by `targetCCZLivePackets_polytime`
and install all three output records from the completed gate. -/
theorem targetCCZLiveUpdate_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str) (live : List Str),
      (∀ r, (operands r).val < live.length) →
      f (tup [wireList (List.ofFn operands),tup (List.ofFn outputs),tup live]) =
        tup (targetCCZLiveUpdate operands outputs live) := by
  obtain ⟨f,hf,h⟩ := nativePadStoreWrite_polytime 3
  refine ⟨f,hf,?_⟩
  intro n operands outputs live hi
  simpa only [wireList,List.map_ofFn,Function.comp_def,targetCCZLiveUpdate] using h (fun r => (operands r).val) outputs live hi

/-- An unaffected logical wire keeps the same live record. -/
theorem targetCCZLiveUpdate_retains {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str)
    (live : List Str) (i : ℕ) (hi : i < live.length) (hMiss : ∀ r, (operands r).val ≠ i) :
    ∃ h : i < (targetCCZLiveUpdate operands outputs live).length,
      (targetCCZLiveUpdate operands outputs live)[i]'h = live[i] :=
  ⟨_,nativePadStoreWrite_retains _ _ _ _ hi hMiss⟩

/-- An updated logical wire reads the matching output packet, using the
actual operand order of the gate. -/
theorem targetCCZLiveUpdate_read {n : ℕ} (operands : Fin 3 → Fin n) (outputs : Fin 3 → Str)
    (live : List Str) (hDistinct : Function.Injective operands) (r : Fin 3) (hr : (operands r).val < live.length) :
    ∃ h : (operands r).val < (targetCCZLiveUpdate operands outputs live).length,
      (targetCCZLiveUpdate operands outputs live)[(operands r).val]'h = outputs r :=
  ⟨_,nativePadStoreWrite_read _ (fun _ _ h => hDistinct (Fin.ext h)) _ _ r hr⟩

end QSampVerif
