import Theorems.Lem_QSampVerif_NativeDistilledPacketKeys
import Theorems.Lem_QSampVerif_ProtocolDistillationTreePrograms

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation TriorthogonalCCZ

/-- The initial private packet-key table for one successfully prepared
resource. Each packet keeps the original root or selected leaf's physical
coordinate order. For a CCZ leaf the replay height is zero. -/
theorem nativePreparationRunPacketKeys_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (bank : List (Str × List Str)) first height,
        first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
          nativePacketKeys (distillationReplayPacketKey (kind.distillationOrientation v) bank first height) := by
  obtain ⟨one,hOne,h⟩ := nativeDistillationPacketKeys_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  let code (block : Fin kind.logicalWires) := StringTransducers.rewriteBits (unary block.val) [] (fun _ => [])
  let basis (block : Fin kind.logicalWires) := StringTransducers.rewriteBits
    [kind.distillationBlockOrientation block] [] (fun _ => [])
  let fs (block : Fin kind.logicalWires) := [field 0,field 1,field 2,code block,field 3,basis block]
  let packet (block : Fin kind.logicalWires) (w : Str) := one (tup ((fs block).map fun f => f w))
  have hPacket (block : Fin kind.logicalWires) : PolyTimeComputable (packet block) := by
    apply hOne.comp
    apply tuple_polytime (fs block)
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact StringTransducers.rewriteBits_polytime ..
    · exact hField 3
    · exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup ((List.ofFn packet).map fun f => f w),tuple_polytime (List.ofFn packet) ?_,?_⟩
  · intro f hf
    obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hf
    exact hPacket b
  intro v bank first height hFit hWidths hDigits
  let a : Fin 4 → Str := ![unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]
  let w := tup (List.ofFn a)
  have hA (i : Fin 4) : field i w = a i := hF i a
  have hAt (block : Fin kind.logicalWires) : packet block w =
      nativePacketKey (distillationReplayPacketKey (kind.distillationOrientation v) bank first height block) := by
    have hCode : code block w = unary block.val := by simp [code,StringTransducers.rewriteBits]
    have hBasis : basis block w = [kind.distillationBlockOrientation block] := by simp [basis,StringTransducers.rewriteBits]
    change one (tup [field 0 w,field 1 w,field 2 w,code block w,field 3 w,basis block w]) = _
    rw [hA,hA,hA,hA,hCode,hBasis]
    apply h _ _ _ _ _ _ hFit hWidths hDigits
    intro j
    simp only [PreparationTreeKind.distillationOrientation,Equiv.symm_apply_apply]
  change tup ((List.ofFn packet).map fun f => f w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]
  rfl

namespace PreparationLeafPlacement

/-- Link the root-key program to the terminal records emitted by the
precise accepted preparation run. The first offset selects an original
leaf or subtree in that run. -/
theorem rootPacketKeysFromRecords_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement kind v base ambient sourceRounds plans) (keys : List Str) first height,
        first+4^height ≤ L.selected.length →
        (∀ j : Fin L.selected.length,
          mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+kind.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let bank := preparationSelectedRunBank kind v base L.first copies keys L.selected
        f (tup [unary (3*7^v),unary first,unary (4^height),tup bank]) =
          nativePacketKeys (distillationReplayPacketKey (kind.distillationOrientation v) (L.distillationBank keys) first height) := by
  obtain ⟨f,hf,h⟩ := nativePreparationRunPacketKeys_polytime kind
  refine ⟨f,hf,?_⟩
  intro v base ambient sourceRounds plans L keys first height hFit hWidths hDigits copies bank
  rw [← show distillationKeyRecords (L.distillationBank keys) = tup bank from L.distillationBank_encode keys]
  exact h v (L.distillationBank keys) first height (by simpa using hFit)
    (L.distillationBank_enough keys hWidths) (L.distillationBank_digits keys hDigits)

end PreparationLeafPlacement

end QSampVerif
