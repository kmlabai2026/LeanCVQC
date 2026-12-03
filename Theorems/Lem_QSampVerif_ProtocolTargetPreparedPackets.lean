import Theorems.Lem_QSampVerif_ProtocolTargetNativeCommands
import Theorems.Lem_QSampVerif_ProtocolNativeRootPads
import Theorems.Lem_QSampVerif_CCZNativeRosterLookup
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeProgramEncoding
open RealCompilerLayout Distillation TriorthogonalCCZ

noncomputable section

/-- A live packet uses the original first leaf's addresses and the
replayed root key for exactly those ordered coordinates. -/
def targetPreparedPacketRecord {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (keys : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length) (row : Fin k.logicalWires) : Str :=
  tup [wireList (List.ofFn (preparationLeafPacket L ⟨0,hLeaf⟩ row)),
    nativePacketKey (distillationReplayPacketKey (k.distillationOrientation v) (L.distillationBank keys) 0 height row)]

/-- Extract a live target packet from the exact accepted preparation
roster. The public addresses come from the original first leaf. The key
is replayed from the private terminal records of the whole selected bank. -/
theorem targetPreparedPacket_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : PreparationLeafPlacement kind v base ambient sourceRounds plans) (keys roster : List Str)
        (height job : ℕ) (row : Fin kind.logicalWires) (hJob : job < roster.length) (hLeaf : 0 < L.selected.length),
        4^height ≤ L.selected.length →
        (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
          (L.copyIndex j).val 0+kind.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        roster[job] = distillationKeyRecords (L.distillationBank keys) →
        f (tup [unary (3*7^v),unary (4^height),unary job,unary row.val,tup roster]) =
          targetPreparedPacketRecord L keys height hLeaf row := by
  obtain ⟨address,hAddress,ha⟩ := cczRosterPacketLookup_polytime
  obtain ⟨readKeys,hReadKeys,hk⟩ := PreparationLeafPlacement.rootPacketKeysFromRecords_polytime kind
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have he (s : Str) : empty s = unary 0 := by simp [empty,StringTransducers.rewriteBits,unary]
  let bank (w : Str) := lookup (tup [field 2 w,field 4 w])
  have hBank : PolyTimeComputable bank := hLookup.comp ((hField 2).tup2 (hField 4))
  let af := [empty,field 2,field 3,field 0,field 4]
  let addresses (w : Str) := address (tup (af.map fun fn => fn w))
  have hAddresses : PolyTimeComputable addresses := by
    apply hAddress.comp
    apply tuple_polytime af
    intro fn hFn
    simp only [af,List.mem_cons,List.not_mem_nil,or_false] at hFn
    rcases hFn with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hEmpty | exact hField _
  let kf := [field 0,empty,field 1,bank]
  let rootKeys (w : Str) := readKeys (tup (kf.map fun fn => fn w))
  have hRootKeys : PolyTimeComputable rootKeys := by
    apply hReadKeys.comp
    apply tuple_polytime kf
    intro fn hFn
    simp only [kf,List.mem_cons,List.not_mem_nil,or_false] at hFn
    rcases hFn with rfl | rfl | rfl | rfl
    all_goals first | exact hEmpty | exact hBank | exact hField _
  let packetKey (w : Str) := lookup (tup [field 3 w,rootKeys w])
  refine ⟨fun w => tup [addresses w,packetKey w],
    hAddresses.tup2 (hLookup.comp ((hField 3).tup2 hRootKeys)),?_⟩
  intro v base ambient sourceRounds plans L keys roster height job row hJob hLeaf hFit hWidths hDigits hRoster
  let n := 3*7^v
  let a : Fin 5 → Str := ![unary n,unary (4^height),unary job,unary row.val,tup roster]
  let w := tup (List.ofFn a)
  have hA (i : Fin 5) : field i w = a i := hF i a
  let leaf : Fin L.selected.length := ⟨0,hLeaf⟩
  let wires := List.ofFn (fun i : Fin (kind.resourceRows v) => unary (L.wire leaf i).val)
  let firstKey := mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex leaf).val 0
  let writtenKeys := tup ((keys.drop firstKey).take (kind.resourceRows v))
  have hLeafBank : ∃ tail : List Str,
      distillationKeyRecords (L.distillationBank keys) = tup (tup [tup wires,writtenKeys] :: tail) := by
    let rows := preparationSelectedRunBank kind v base L.first
      (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected
    have hPos : 0 < rows.length := by simpa [rows,preparationSelectedRunBank] using hLeaf
    refine ⟨rows.drop 1,?_⟩
    have hHead : rows[0] = tup [tup wires,writtenKeys] := by
      refine (L.record_eq keys leaf).trans ?_
      simp only [wireList,List.map_ofFn,Function.comp_def]
      rfl
    rw [L.distillationBank_encode keys]
    change tup rows = _
    have hCons : rows = rows[0] :: rows.drop 1 := by
      simpa only [List.drop_zero] using List.drop_eq_getElem_cons hPos
    exact congrArg tup (hCons.trans (congrArg (fun head => head :: rows.drop 1) hHead))
  obtain ⟨tail,hTail⟩ := hLeafBank
  have hAddr : addresses w = wireList (List.ofFn (preparationLeafPacket L leaf row)) := by
    change address (tup [empty w,field 2 w,field 3 w,field 0 w,field 4 w]) = _
    rw [he,hA,hA,hA,hA]
    have hWidth : row.val*n+n ≤ wires.length := by
      rw [List.length_ofFn,← Nat.succ_mul]
      exact Nat.mul_le_mul_right n row.isLt
    exact (ha roster wires writtenKeys tail 0 job row.val n (by simpa using hJob)
      (by simpa only [Nat.zero_add] using hRoster.trans hTail) hWidth).trans (preparationLeafPacket_code L leaf row)
  have hBank' : bank w = distillationKeyRecords (L.distillationBank keys) := by
    change lookup (tup [field 2 w,field 4 w]) = _
    rw [show field 2 w = unary job from hA 2,show field 4 w = tup roster from hA 4,hl _ _ hJob,hRoster]
  let masks := distillationReplayPacketKey (kind.distillationOrientation v) (L.distillationBank keys) 0 height
  have hKey : rootKeys w = nativePacketKeys masks := by
    change readKeys (tup [field 0 w,empty w,field 1 w,bank w]) = _
    rw [hA,he,hA,hBank',L.distillationBank_encode keys]
    exact hk L keys 0 height (by simpa using hFit) hWidths hDigits
  have hPacket : packetKey w = nativePacketKey (masks row) := by
    change lookup (tup [field 3 w,rootKeys w]) = _
    rw [show field 3 w = unary row.val from hA 3,hKey,nativePacketKeys,hl _ _ (by simp),List.getElem_ofFn]
  change tup [addresses w,packetKey w] = _
  rw [hAddr,hPacket]
  rfl

end
end QSampVerif
