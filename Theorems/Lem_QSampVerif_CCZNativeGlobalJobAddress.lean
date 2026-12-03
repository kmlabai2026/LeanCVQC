import Theorems.Lem_QSampVerif_CCZNativeTreeJobIndex
import Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2100000

namespace QSampVerif.TriorthogonalCCZ

/-- The original full roster around one particular target CCZ gate. -/
def cczGlobalJobs (depth : ℕ) (before after : List PreparationTreeKind) : List PreparationTreeKind :=
  before ++ gatePreparationJobs (cczDistillationNodes depth) true ++ after

/-- The full roster and the absolute root address determine its two
surrounding job lists. -/
theorem cczGlobalJobs_split_eq {depth : ℕ} {before after otherBefore otherAfter : List PreparationTreeKind}
    (hJobs : cczGlobalJobs depth before after = cczGlobalJobs depth otherBefore otherAfter)
    (hPosition : before.length = otherBefore.length) : before = otherBefore ∧ after = otherAfter := by
  let block := gatePreparationJobs (cczDistillationNodes depth) true
  have hLists : before ++ (block ++ after) = otherBefore ++ (block ++ otherAfter) := by
    simpa only [cczGlobalJobs,List.append_assoc,block] using hJobs
  have hBefore : before = otherBefore := by
    have he := congrArg (List.take before.length) hLists
    rw [List.take_append_of_le_length le_rfl,List.take_length,hPosition,
      List.take_append_of_le_length le_rfl,List.take_length] at he
    exact he
  subst otherBefore
  exact ⟨rfl,List.append_cancel_left (List.append_cancel_left hLists)⟩

private def embedJob {A : Type} (before block after : List A) (i : Fin block.length) :
    Fin (before ++ block ++ after).length :=
  ⟨before.length+i.val,by simp only [List.length_append]; have := i.isLt; omega⟩

private theorem embedJob_at {A : Type} (before block after : List A) (i : Fin block.length) :
    (before ++ block ++ after)[(embedJob before block after i).val] = block[i] := by
  apply (List.getElem_eq_iff _).mpr
  simp only [embedJob,List.append_assoc]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]
  exact List.getElem?_eq_getElem i.isLt

def cczGlobalLeafJob (depth : ℕ) (before after : List PreparationTreeKind) : Fin (cczGlobalJobs depth before after).length :=
  embedJob before (gatePreparationJobs (cczDistillationNodes depth) true) after ⟨0,by
    simp only [gatePreparationJobs,List.length_append]
    have h : 0 < cczEvaluationJobs.length := by decide
    omega⟩

theorem cczGlobalLeafJob_kind (depth : ℕ) (before after : List PreparationTreeKind) :
    (cczGlobalJobs depth before after)[(cczGlobalLeafJob depth before after).val] = .ccz :=
  (embedJob_at _ _ _ _).trans rfl

def cczGlobalAuxJob (before after : List PreparationTreeKind) {depth : ℕ}
    (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) : Fin (cczGlobalJobs depth before after).length :=
  ⟨cczNodeRosterBase (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val+s.job.val,by
    have h := (embedJob before (gatePreparationJobs (cczDistillationNodes depth) true) after (cczTreeAuxGateJob node s)).isLt
    change before.length+(cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+s.job.val) <
      (cczGlobalJobs depth before after).length at h
    unfold cczNodeRosterBase at h ⊢
    omega⟩

theorem cczGlobalAuxJob_kind (before after : List PreparationTreeKind) {depth : ℕ}
    (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    (cczGlobalJobs depth before after)[(cczGlobalAuxJob before after node s).val] = s.kind := by
  let sub := gatePreparationJobs (cczDistillationNodes depth) true
  let i := cczTreeAuxGateJob node s
  have h : embedJob before sub after i = cczGlobalAuxJob before after node s := by
    apply Fin.ext
    change before.length+(cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+s.job.val) =
      cczNodeRosterBase (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val+s.job.val
    unfold cczNodeRosterBase
    omega
  have he := (embedJob_at before sub after i).trans (cczTreeAuxGateJob_kind node s)
  change (cczGlobalJobs depth before after)[(embedJob before sub after i).val] = s.kind at he
  rwa [h] at he

theorem cczGlobalAuxJob_val (before after : List PreparationTreeKind) {depth : ℕ}
    (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    (cczGlobalAuxJob before after node s).val =
      cczNodeRosterBase (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val+s.job.val := rfl

private theorem cczGlobalAuxJob_same (before after : List PreparationTreeKind) {depth : ℕ}
    (node next : CCZTreeNode depth) (s t : CCZPreparedAuxPacket)
    (e : (cczGlobalAuxJob before after node s).val = (cczGlobalAuxJob before after next t).val) :
    node = next ∧ s.job.val = t.job.val := by
  simp only [cczGlobalAuxJob_val,cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length] at e
  have hs : s.job.val < 271 := s.job.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have ht : t.job.val < 271 := t.job.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have ho : (cczTreeNodeOrdinal node).val = (cczTreeNodeOrdinal next).val := by omega
  exact ⟨cczTreeNodeOrdinal_injective _ (Fin.ext ho),by omega⟩

private theorem preparedAuxPacket_injective : Function.Injective
    (fun s : CCZPreparedAuxPacket => (s.job.val,s.packet.val)) := by
  intro s t h
  have hj := congrArg Prod.fst h
  have hp := congrArg Prod.snd h
  rcases s with a | (a | (⟨a,r⟩ | ⟨a,r⟩)) <;>
    rcases t with b | (b | (⟨b,u⟩ | ⟨b,u⟩)) <;>
    simp only [CCZPreparedAuxPacket.job,CCZPreparedAuxPacket.packet] at hj hp <;> try omega
  · exact congrArg Sum.inl (Fin.ext hj)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · change 162+a.val = 162+b.val at hj
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext (Nat.add_left_cancel hj)) (Fin.ext hp))
  · change 229+a.val = 229+b.val at hj
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext (Nat.add_left_cancel hj))
      (PreparationTreeKind.cnotGadgetEndpoints.injective (Fin.ext hp)))

private theorem physicalRow_eq {m n width : ℕ} (a : Fin m) (b : Fin n) (j k : Fin width)
    (h : (finProdFinEquiv (a,j)).val = (finProdFinEquiv (b,k)).val) : a.val = b.val ∧ j = k := by
  change j.val+width*a.val = k.val+width*b.val at h
  have hw : 0 < width := Nat.zero_lt_of_lt j.isLt
  have hQuot := congrArg (· / width) h
  have hRem := congrArg (· % width) h
  simp only [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt k.isLt,zero_add] at hQuot
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] at hRem
  exact ⟨hQuot,Fin.ext hRem⟩

/-- Translate every physical packet in the public CCZ tree to its
original globally selected source address. Leaves keep their selected
positions, and each four-ary auxiliary keeps its own first selected copy. -/
def cczTreePreparedAddress (v depth : ℕ) (before after : List PreparationTreeKind) :
    CCZTreePacket depth × Fin (3*7^v) → PreparedRosterAddress v depth (cczGlobalJobs depth before after)
  | (.inl (leaf,r),j) =>
    let job := cczGlobalLeafJob depth before after
    let h : (cczGlobalJobs depth before after)[job] = .ccz := cczGlobalLeafJob_kind depth before after
    let count : 14^depth = (cczGlobalJobs depth before after)[job].realCopies depth :=
      congrArg (fun k => k.realCopies depth) h.symm
    let rows : 3*(3*7^v) = (cczGlobalJobs depth before after)[job].resourceRows v :=
      congrArg (fun k => k.resourceRows v) h.symm
    ⟨job,Fin.cast count leaf,Fin.cast rows (finProdFinEquiv (r,j))⟩
  | (.inr (node,p),j) =>
    let s := cczPreparedAuxPacketEquiv p
    let job := cczGlobalAuxJob before after node s
    let h : (cczGlobalJobs depth before after)[job] = s.kind := cczGlobalAuxJob_kind before after node s
    let pos : 0 < s.kind.realCopies depth := by cases s.kind <;> exact Nat.pow_pos (by decide)
    let first := pos.trans_eq (congrArg (fun k => k.realCopies depth) h.symm)
    let rows : s.kind.logicalWires*(3*7^v) = (cczGlobalJobs depth before after)[job].resourceRows v :=
      congrArg (fun k => k.resourceRows v) h.symm
    ⟨job,⟨0,first⟩,Fin.cast rows (finProdFinEquiv (s.packet,j))⟩

theorem cczTreePreparedAddress_injective (v depth : ℕ) (before after : List PreparationTreeKind) :
    Function.Injective (cczTreePreparedAddress v depth before after) := by
  rintro ⟨(⟨a,r⟩ | ⟨node,p⟩),j⟩ ⟨(⟨b,u⟩ | ⟨next,q⟩),k⟩ h
  · have hl := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.2.1.val) h
    have hw := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.2.2.val) h
    have hR := physicalRow_eq r u j k hw
    exact Prod.ext (congrArg Sum.inl (Prod.ext (Fin.ext hl) (Fin.ext hR.1))) hR.2
  · have hJ := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.1.val) h
    change before.length+0 = (cczGlobalAuxJob before after next (cczPreparedAuxPacketEquiv q)).val at hJ
    rw [cczGlobalAuxJob_val] at hJ
    unfold cczNodeRosterBase at hJ
    have hNonempty : cczEvaluationJobs.length > 0 := by decide
    omega
  · have hJ := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.1.val) h
    change (cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv p)).val = before.length+0 at hJ
    rw [cczGlobalAuxJob_val] at hJ
    unfold cczNodeRosterBase at hJ
    have hNonempty : cczEvaluationJobs.length > 0 := by decide
    omega
  · let s := cczPreparedAuxPacketEquiv p
    let t := cczPreparedAuxPacketEquiv q
    have hj := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.1.val) h
    have hJ := cczGlobalAuxJob_same before after node next s t hj
    have hw := congrArg (fun x : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => x.2.2.val) h
    have hR := physicalRow_eq s.packet t.packet j k hw
    have hST : s = t := preparedAuxPacket_injective (Prod.ext hJ.2 hR.1)
    exact Prod.ext (congrArg Sum.inr (Prod.ext hJ.1 (cczPreparedAuxPacketEquiv.injective hST))) hR.2

end QSampVerif.TriorthogonalCCZ
