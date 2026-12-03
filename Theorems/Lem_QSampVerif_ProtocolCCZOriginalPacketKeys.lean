import Theorems.Lem_QSampVerif_CCZNativeUseKeyIds
import Theorems.Lem_QSampVerif_ProtocolNativeCurrentPacketKeys

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode Distillation HonestSourceEval

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem roster_length : P.roster.length = (cczGlobalJobs depth before after).length := by
  simp [CCZGlobalPreparationLayout.roster,preparationSelectedRosterBank]

/-- Recover the exact private key at a packet position of the original
accepted global roster. The same record also provides the quantum wires. -/
noncomputable def originalKeyAt (job : Fin (cczGlobalJobs depth before after).length)
    (row : Fin ((cczGlobalJobs depth before after)[job]).logicalWires) (first height : ℕ)
    (hFit : first+4^height ≤ ((cczGlobalJobs depth before after)[job]).realCopies depth)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) : NativeRosterKeyOrigin v P.roster := by
  let jobs := cczGlobalJobs depth before after
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  let j : Fin P.roster.length := Fin.cast P.roster_length.symm job
  refine ⟨jobs[job],L.distillationBank P.keys,first,height,j,row,?_,?_,?_,?_⟩
  · have hAt := preparationRosterLeafPlacement_at v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
    change P.roster[j.val]? = some (tup (preparationSelectedRunBank jobs[job] v P.base L.first P.copies P.keys L.selected)) at hAt
    rw [List.getElem?_eq_getElem j.isLt,Option.some.injEq] at hAt
    exact hAt.trans (L.distillationBank_encode P.keys).symm
  · rw [L.distillationBank_length]
    exact hFit.trans_eq (preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job).symm
  · exact L.distillationBank_enough P.keys (preparationRosterLeafPlacement_keyWidth v depth P.bits P.base ambient P.sourceRounds
      P.π jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job)
  · exact L.distillationBank_digits P.keys hDigits

private theorem originalKeyAt_code (job : Fin (cczGlobalJobs depth before after).length)
    (row : Fin ((cczGlobalJobs depth before after)[job]).logicalWires) (first height : ℕ)
    (hFit : first+4^height ≤ ((cczGlobalJobs depth before after)[job]).realCopies depth)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    (P.originalKeyAt job row first height hFit hDigits).code =
      tup [((cczGlobalJobs depth before after)[job]).code,unary first,unary (4^height),unary job.val,unary row.val] := rfl

private theorem aux_not_ccz (s : CCZPreparedAuxPacket) : s.kind ≠ .ccz := by
  rcases s with a | (a | (a | a)) <;> simp [CCZPreparedAuxPacket.kind]

/-- Translate each identifier from the actual CCZ tree role chart to its
matching accepted raw terminal record, including selected leaf copies. -/
noncomputable def originalPacketKey (p : CCZTreePacket depth) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    NativeRosterKeyOrigin v P.roster :=
  match p with
  | .inl (leaf,r) =>
    let job := cczGlobalLeafJob depth before after
    let h : (cczGlobalJobs depth before after)[job] = .ccz := cczGlobalLeafJob_kind depth before after
    P.originalKeyAt job (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r) leaf.val 0
      (by rw [h]; exact leaf.isLt) hDigits
  | .inr (node,p) =>
    let s := cczPreparedAuxPacketEquiv p
    let job := cczGlobalAuxJob before after node s
    let h : (cczGlobalJobs depth before after)[job] = s.kind := cczGlobalAuxJob_kind before after node s
    P.originalKeyAt job (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) s.packet) 0 depth
      (by rw [h,PreparationTreeKind.realCopies_of_four s.kind depth (aux_not_ccz s)]; simp) hDigits

theorem originalPacketKey_code (p : CCZTreePacket depth) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    (P.originalPacketKey p hDigits).code = (cczTreeOriginalKeyId before after p).code := by
  rcases p with ⟨leaf,r⟩ | ⟨node,p⟩
  · simp only [originalPacketKey,originalKeyAt_code,cczTreeOriginalKeyId,CCZOriginalPacketKeyId.code]
    let job := cczGlobalLeafJob depth before after
    change tup [((cczGlobalJobs depth before after)[job]).code,unary leaf.val,unary (4^0),unary job.val,unary r.val] = _
    rw [show ((cczGlobalJobs depth before after)[job]).code = PreparationTreeKind.ccz.code from
      congrArg PreparationTreeKind.code (cczGlobalLeafJob_kind depth before after)]
  · simp only [originalPacketKey,originalKeyAt_code,Fin.val_cast,cczTreeOriginalKeyId,CCZOriginalPacketKeyId.code,
      cczUseAuxKeyId,cczGlobalAuxJob_val,firstNodeJob]
    rw [show (cczGlobalJobs depth before after)[cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv p)] =
      (cczPreparedAuxPacketEquiv p).kind from cczGlobalAuxJob_kind before after node (cczPreparedAuxPacketEquiv p)]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
