import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalPacketKeys
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- Initial native packet keys at the accepted preparation handoff. A
gadget has already received the two terminal lower-track CNOTs. -/
noncomputable def nativePreparedPacketKeys (kind : PreparationTreeKind) (v : ℕ)
    (bank : List (Str × List Str)) (first height : ℕ) : RegisterKeys v kind.logicalWires :=
  match kind with
  | .cnotPair => gadgetTerminalPacketKeys
      (distillationReplayPacketKey (PreparationTreeKind.cnotPair.distillationOrientation v) bank first height)
  | .zero => distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v) bank first height
  | .plus => distillationReplayPacketKey (PreparationTreeKind.plus.distillationOrientation v) bank first height
  | .hadamard => distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v) bank first height
  | .ccz => distillationReplayPacketKey (PreparationTreeKind.ccz.distillationOrientation v) bank first height

private theorem nativePreparedPacketKeys_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (bank : List (Str × List Str)) first height,
        first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords bank]) =
          nativePacketKeys (nativePreparedPacketKeys kind v bank first height) := by
  cases kind
  · exact nativePreparationRunPacketKeys_polytime .zero
  · exact nativePreparationRunPacketKeys_polytime .plus
  · exact nativePreparationRunPacketKeys_polytime .hadamard
  · exact nativeGadgetTerminalPacketKeys_polytime
  · exact nativePreparationRunPacketKeys_polytime .ccz

private theorem nativeRosterPacketKeyForKind_polytime (kind : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (roster : List Str) (bank : List (Str × List Str)) first height
        (job : Fin roster.length) (row : Fin kind.logicalWires),
        roster[job] = distillationKeyRecords bank → first+4^height ≤ bank.length →
        (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
        (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
        f (tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]) =
          nativePacketKey (nativePreparedPacketKeys kind v bank first height row) := by
  obtain ⟨keys,hKeys,hk⟩ := nativePreparedPacketKeys_polytime kind
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let bank (w : Str) := lookup (tup [field 3 w,field 5 w])
  have hBank : PolyTimeComputable bank := hLookup.comp ((hField 3).tup2 (hField 5))
  let args (w : Str) := tup [field 0 w,field 1 w,field 2 w,bank w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,field 1,field 2,bank]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hBank
  refine ⟨fun w => lookup (tup [field 4 w,keys (args w)]),hLookup.comp ((hField 4).tup2 (hKeys.comp hArgs)),?_⟩
  intro v roster leaves first height job row hJob hFit hWidths hDigits
  let cells : Fin 6 → Str := ![unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]
  let w := tup (List.ofFn cells)
  have hA (j : Fin 6) : field j w = cells j := hF j cells
  have hBank' : bank w = distillationKeyRecords leaves := by
    change lookup (tup [field 3 w,field 5 w]) = _
    rw [show field 3 w = unary job.val from hA 3,show field 5 w = tup roster from hA 5,hl _ _ job.isLt]
    exact hJob
  have hArgs' : args w = tup [unary (3*7^v),unary first,unary (4^height),distillationKeyRecords leaves] := by
    change tup [field 0 w,field 1 w,field 2 w,bank w] = _
    rw [hA,hA,hA,hBank']
    rfl
  let output := List.ofFn fun r => nativePacketKey (nativePreparedPacketKeys kind v leaves first height r)
  have hKeys' : keys (args w) = tup output := (congrArg keys hArgs').trans (hk v leaves first height hFit hWidths hDigits)
  have hRow : row.val < output.length := by simp [output]
  change lookup (tup [field 4 w,keys (args w)]) = _
  rw [show field 4 w = unary row.val from hA 4,hKeys',hl _ _ hRow]
  exact List.getElem_ofFn _

/-- Recover the exact original key for an addressed roster packet. The
same job and packet ordinal used to place the command select its masks. -/
theorem nativeRosterPacketKey_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (kind : PreparationTreeKind) v (roster : List Str) (bank : List (Str × List Str)) first height
      (job : Fin roster.length) (row : Fin kind.logicalWires),
      roster[job] = distillationKeyRecords bank → first+4^height ≤ bank.length →
      (∀ leaf ∈ bank, kind.resourceRows v ≤ leaf.2.length) →
      (∀ leaf ∈ bank, ∀ w ∈ leaf.2, w.length ≤ 2) →
      f (tup [kind.code,tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]]) =
        nativePacketKey (nativePreparedPacketKeys kind v bank first height row) := by
  choose onKind hKind hK using nativeRosterPacketKeyForKind_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let tags : Fin 5 → PreparationTreeKind := ![.zero,.plus,.hadamard,.cnotPair,.ccz]
  let index (kind : PreparationTreeKind) : Fin 5 :=
    match kind with | .zero => 0 | .plus => 1 | .hadamard => 2 | .cnotPair => 3 | .ccz => 4
  let toIndex (w : Str) := unary (4*(w.getD 0 false).toNat+2*(w.getD 1 false).toNat+(w.getD 2 false).toNat)
  obtain ⟨select,hSelect,hs⟩ := FiniteStateReadout.bounded_polytime 3 toIndex
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let options (w : Str) := tup (List.ofFn fun k => onKind (tags k) (field 1 w))
  have hOptions : PolyTimeComputable options := by
    have h := tuple_polytime (List.ofFn (fun k => onKind (tags k) ∘ field 1)) (fun f hf => by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
      exact (hKind (tags k)).comp (hField 1))
    simpa only [options,List.map_ofFn,Function.comp_def] using h
  refine ⟨fun w => lookup (tup [select (field 0 w),options w]),hLookup.comp ((hSelect.comp (hField 0)).tup2 hOptions),?_⟩
  intro kind v roster leaves first height job row hJob hFit hWidths hDigits
  let payload := tup [unary (3*7^v),unary first,unary (4^height),unary job.val,unary row.val,tup roster]
  let w := tup [kind.code,payload]
  let choices := List.ofFn fun k => onKind (tags k) payload
  have h0 : field 0 w = kind.code := hF 0 ![kind.code,payload]
  have h1 : field 1 w = payload := hF 1 ![kind.code,payload]
  have hSelect' : select (field 0 w) = unary (index kind).val := by
    rw [h0,hs _ (by cases kind <;> decide)]
    cases kind <;> rfl
  have hChoices : options w = tup choices := by
    change tup (List.ofFn fun k => onKind (tags k) (field 1 w)) = _
    rw [h1]
  have hKindAt : tags (index kind) = kind := by cases kind <;> rfl
  have hIn : (index kind).val < choices.length := by simp [choices]
  change lookup (tup [select (field 0 w),options w]) = _
  rw [hSelect',hChoices,hl _ _ hIn]
  simp only [choices,List.getElem_ofFn,hKindAt]
  exact hK kind v roster leaves first height job row hJob hFit hWidths hDigits

end QSampVerif
