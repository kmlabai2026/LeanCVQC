import Theorems.Lem_QSampVerif_CCZNativePreparedAuxChart
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedAuxiliary
import Theorems.Lem_QSampVerif_ProtocolTargetCCZLocalBank

set_option autoImplicit false
set_option maxRecDepth 10600
set_option maxHeartbeats 5600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

/-- The actual node job occupying one relative auxiliary position of the
shared ten-cut injection. Both gadget members use the same original job. -/
def nodeUseAuxJob (i : Fin 14) : TargetCCZAuxPacket → CCZPreparedAuxJob
  | .hadamard g _ => .inr (.inr (.inl (CCZNodeAuxPacket.hadamardRoster (.inl (i,g)))))
  | .gadget g _ => .inr (.inr (.inr (finProdFinEquiv (i,g))))
  | .lower g j => .inl (cczZeroPreparationIndex (.inr (.inr (i,g,j))))

theorem nodeUseAuxJob_kind (i : Fin 14) (p : TargetCCZAuxPacket) : (nodeUseAuxJob i p).kind = p.kind := by
  cases p <;> rfl

def nodeUseAuxAddress (i : Fin 14) : TargetCCZAuxPacket → CCZNodeAuxPacket
  | .hadamard g e => CCZNodeAuxPacket.useH i g e
  | .gadget g e => CCZNodeAuxPacket.gadget i g e
  | .lower g j => CCZNodeAuxPacket.lower i g j

theorem nodeUseAuxJob_packet (i : Fin 14) (p : TargetCCZAuxPacket) :
    (nodeUseAuxJob i p).nodePacket (Fin.cast (congrArg PreparationTreeKind.logicalWires (nodeUseAuxJob_kind i p).symm)
      p.row) = nodeUseAuxAddress i p := by
  cases p with
  | hadamard g e => rfl
  | gadget g e =>
    change CCZNodeAuxPacket.gadget ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm
      (finProdFinEquiv (i,g))).1 ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm
      (finProdFinEquiv (i,g))).2 (PreparationTreeKind.cnotGadgetEndpoints.symm (PreparationTreeKind.cnotGadgetEndpoints e)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  | lower g r =>
    exact cczPreparedAuxPacket_lowerZero i g r

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

noncomputable def relativeUseLeaf (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket) :
    PreparationLeafPlacement p.kind v P.base ambient P.sourceRounds P.plans :=
  let a := nodeUseAuxJob i p
  let j := auxJob (before := before) (after := after) node a
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit j
  ((auxJob_kind (before := before) (after := after) node a).trans (nodeUseAuxJob_kind i p)) ▸ L

private theorem relativeUseLeaf_data {a b : PreparationTreeKind} (h : a = b)
    {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement a v base ambient sourceRounds plans) (K : List Str) :
    let L' : PreparationLeafPlacement b v base ambient sourceRounds plans := h ▸ L
    L'.selected = L.selected ∧ L'.distillationBank K = L.distillationBank K ∧
    ∀ (j : Fin L'.selected.length),
      (L'.copyIndex j).val = (L.copyIndex (Fin.cast (congrArg List.length (show L'.selected = L.selected by cases h; rfl)) j)).val := by
  cases h
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem relativeUseLeaf_bank (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket) :
    (P.relativeUseLeaf node i p).distillationBank P.keys = P.auxRootBank node (nodeUseAuxJob i p) :=
  (relativeUseLeaf_data _ _ P.keys).2.1

theorem relativeUseLeaf_length (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket) :
    (P.relativeUseLeaf node i p).selected.length = 4^depth := by
  let a := nodeUseAuxJob i p
  let jobs := cczGlobalJobs depth before after
  let j := auxJob (before := before) (after := after) node a
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit j
  have hk : jobs[j] = p.kind := (auxJob_kind (before := before) (after := after) node a).trans (nodeUseAuxJob_kind i p)
  have he : (P.relativeUseLeaf node i p).selected = L.selected := (relativeUseLeaf_data hk L P.keys).1
  have hn : p.kind ≠ .ccz := by cases p <;> simp [TargetCCZAuxPacket.kind]
  rw [he,preparationRosterLeafPlacement_count,hk,PreparationTreeKind.realCopies_of_four _ _ hn]

private theorem relativeUseLeaf_transport_width {a b : PreparationTreeKind} (h : a = b)
    {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement a v base ambient sourceRounds plans) (K : List Str)
    (hWidth : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+a.resourceRows v ≤ K.length) :
    let T : PreparationLeafPlacement b v base ambient sourceRounds plans := h ▸ L
    ∀ j : Fin T.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (T.copyIndex j).val 0+b.resourceRows v ≤ K.length := by
  cases h
  exact hWidth

theorem relativeUseLeaf_keyWidth (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket)
    (q : Fin (P.relativeUseLeaf node i p).selected.length) :
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 P.sourceRounds P.plans)
      ((P.relativeUseLeaf node i p).copyIndex q).val 0+p.kind.resourceRows v ≤ P.keys.length := by
  let a := nodeUseAuxJob i p
  let jobs := cczGlobalJobs depth before after
  let j := auxJob (before := before) (after := after) node a
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit j
  have hk : jobs[j] = p.kind := (auxJob_kind (before := before) (after := after) node a).trans (nodeUseAuxJob_kind i p)
  exact relativeUseLeaf_transport_width hk L P.keys
    (preparationRosterLeafPlacement_keyWidth v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit j) q

/-- A relative view of the original auxiliary key records. The original
roster remains an unchanged suffix for incoming-packet key origins. -/
noncomputable def relativeUseRoster (node : CCZTreeNode depth) (i : Fin 14) : List Str :=
  [] :: ((List.ofFn (fun g : Fin 4 => distillationKeyRecords
      (P.auxRootBank node (nodeUseAuxJob i (.hadamard g 0))))) ++
    (List.ofFn (fun g : Fin 3 => distillationKeyRecords
      (P.auxRootBank node (nodeUseAuxJob i (.gadget g ((false,false,0),0)))))) ++
    (List.ofFn (fun g : Fin 6 => distillationKeyRecords
      (P.auxRootBank node (nodeUseAuxJob i (.lower ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm g).1
        ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm g).2))))) ++ P.roster)

theorem relativeUseRoster_at (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket) :
    (P.relativeUseRoster node i)[p.jobOffset]? = some (distillationKeyRecords ((P.relativeUseLeaf node i p).distillationBank P.keys)) := by
  rw [P.relativeUseLeaf_bank]
  cases p with
  | hadamard g e =>
    simp only [TargetCCZAuxPacket.jobOffset,Nat.add_comm 1 g.val,relativeUseRoster,List.getElem?_cons_succ,List.append_assoc]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact g.isLt),List.getElem?_ofFn,dif_pos g.isLt]
    rfl
  | gadget g e =>
    simp only [TargetCCZAuxPacket.jobOffset,show 5+g.val = 4+g.val+1 by omega,relativeUseRoster,List.getElem?_cons_succ,List.append_assoc]
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [List.length_ofFn]; exact g.isLt),List.getElem?_ofFn,dif_pos g.isLt]
    rfl
  | lower g r =>
    simp only [TargetCCZAuxPacket.jobOffset,show 8+2*g.val+r.val = 4+(3+(2*g.val+r.val))+1 by omega,
      relativeUseRoster,List.getElem?_cons_succ,List.append_assoc]
    have hg : 2*g.val+r.val < 6 := by have := g.isLt; have := r.isLt; omega
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hg),List.getElem?_ofFn,dif_pos hg]
    have hi : (⟨2*g.val+r.val,hg⟩ : Fin 6) = (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6) (g,r) := Fin.ext (Nat.add_comm ..)
    rw [hi,Equiv.symm_apply_apply]

/-- Exact relative auxiliary bank for the original Section 10 node
invocation. No independent terminal records are introduced. -/
theorem relativeUseAuxBank_exists (node : CCZTreeNode depth) (i : Fin 14) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v 0 depth (P.relativeUseRoster node i),
      ∀ (p : TargetCCZAuxPacket) (hLeaf : 0 < (P.relativeUseLeaf node i p).selected.length),
        R.packet p = targetLivePacket (preparationLeafPacket (P.relativeUseLeaf node i p) ⟨0,hLeaf⟩ p.row)
          (nativePreparedPacketKeys p.kind v ((P.relativeUseLeaf node i p).distillationBank P.keys) 0 depth p.row) := by
  exact targetCCZAuxiliary_fromLeaves (P.relativeUseLeaf node i) P.keys (P.relativeUseRoster node i)
    (fun p => (P.relativeUseLeaf_length node i p).ge) (P.relativeUseLeaf_keyWidth node i) hDigits
    (fun p => by simpa only [Nat.zero_add] using P.relativeUseRoster_at node i p)


private theorem castRelativeLeafPacket {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k')
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (r : Fin k'.logicalWires) (j : Fin (3*7^v))
    (hOld : 0 < L.selected.length) (hNew : 0 < (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected.length) :
    preparationLeafPacket (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans) ⟨0,hNew⟩ r j =
      L.wire ⟨0,hOld⟩ (finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r,j)) := by
  cases h
  rfl

theorem relativeUseLeaf_packet (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket)
    (j : Fin (3*7^v)) (hLeaf : 0 < (P.relativeUseLeaf node i p).selected.length) :
    preparationLeafPacket (P.relativeUseLeaf node i p) ⟨0,hLeaf⟩ p.row j =
      P.place (.inr (node,nodeUseAuxAddress i p),j) := by
  let a := nodeUseAuxJob i p
  let jobs := cczGlobalJobs depth before after
  let job := auxJob (before := before) (after := after) node a
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hk := auxJob_kind (before := before) (after := after) node a
  have hp := nodeUseAuxJob_kind i p
  have hCount : L.selected.length = jobs[job].realCopies depth :=
    preparationRosterLeafPlacement_count v depth P.bits P.base ambient P.sourceRounds P.π jobs
      P.tapes P.keys P.tapes_length P.dataFits P.keysFit job
  have hOld : 0 < L.selected.length := by rw [hCount]; exact (auxRoot (before := before) (after := after) node a).2.isLt
  let row := Fin.cast (congrArg PreparationTreeKind.logicalWires hp.symm) p.row
  have he := castRelativeLeafPacket (hk.trans hp) L p.row j hOld hLeaf
  let left := P.globalRosterWires ⟨(auxRoot (before := before) (after := after) node a).1,
    (auxRoot (before := before) (after := after) node a).2,
    Fin.cast (congrArg (fun k => k.resourceRows v) hk.symm)
      (a.kind.flattenedResource v (row,finProdFinEquiv.symm j))⟩
  have heq : preparationLeafPacket (P.relativeUseLeaf node i p) ⟨0,hLeaf⟩ p.row j = left := by
    refine he.trans ?_
    change L.wire ⟨0,hOld⟩ (finProdFinEquiv (Fin.cast (congrArg PreparationTreeKind.logicalWires (hk.trans hp).symm) p.row,j)) =
      L.wire ⟨0,hOld⟩ (Fin.cast (congrArg (fun k => k.resourceRows v) hk.symm)
        (a.kind.flattenedResource v (row,finProdFinEquiv.symm j)))
    apply congrArg (L.wire ⟨0,hOld⟩)
    apply Fin.ext
    change j.val+(3*7^v)*p.row.val = (finProdFinEquiv (finProdFinEquiv.symm j) : Fin (3*7^v)).val+(3*7^v)*row.val
    rw [Equiv.apply_symm_apply]
    rfl
  have hword := P.auxRootWord_packet node a row (finProdFinEquiv.symm j) (fun r => decide (r = left))
  rw [nodeUseAuxJob_packet,Equiv.apply_symm_apply] at hword
  change decide (left = left) = decide (P.place (.inr (node,nodeUseAuxAddress i p),j) = left) at hword
  exact heq.trans (of_decide_eq_true (hword.symm.trans (decide_eq_true rfl))).symm

private theorem nativePreparedPacketKeys_cast {a b : PreparationTreeKind} (h : a = b)
    (bank : List (Str × List Str)) (r : Fin b.logicalWires) :
    nativePreparedPacketKeys a v bank 0 depth (Fin.cast (congrArg PreparationTreeKind.logicalWires h.symm) r) =
      nativePreparedPacketKeys b v bank 0 depth r := by cases h; rfl

theorem relativeUseLeaf_pad (node : CCZTreeNode depth) (i : Fin 14) (p : TargetCCZAuxPacket)
    (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    nativePreparedPacketKeys p.kind v ((P.relativeUseLeaf node i p).distillationBank P.keys) 0 depth p.row =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits := by
  rw [P.relativeUseLeaf_bank,← nativePreparedPacketKeys_cast (nodeUseAuxJob_kind i p)]
  rw [← P.auxRootPad,nodeUseAuxJob_packet]

/-- The relative bank identifies exactly the original physical packet. -/
theorem relativeUseAuxBank_physical (node : CCZTreeNode depth) (i : Fin 14) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2) :
    ∃ R : TargetCCZAuxiliaryBank v 0 depth (P.relativeUseRoster node i), ∀ p : TargetCCZAuxPacket,
      R.packet p = targetLivePacket (fun j => P.place (.inr (node,nodeUseAuxAddress i p),j))
        (P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) hDigits) := by
  obtain ⟨R,hR⟩ := P.relativeUseAuxBank_exists node i hDigits
  refine ⟨R,fun p => ?_⟩
  have hLeaf : 0 < (P.relativeUseLeaf node i p).selected.length := by rw [P.relativeUseLeaf_length]; positivity
  rw [hR p hLeaf,P.relativeUseLeaf_pad node i p hDigits]
  exact congrArg (fun place => targetLivePacket place _) (funext (fun j => P.relativeUseLeaf_packet node i p j hLeaf))

noncomputable def relativeUseIncomingOrigin (node : CCZTreeNode depth) (i : Fin 14)
    (o : NativeRosterKeyOrigin v P.roster) : NativeRosterKeyOrigin v (P.relativeUseRoster node i) where
  kind := o.kind
  bank := o.bank
  first := o.first
  height := o.height
  job := ⟨14+o.job.val,by
    simp only [relativeUseRoster,List.length_cons,List.length_append,List.length_ofFn]
    have := o.job.isLt
    omega⟩
  row := o.row
  jobRecord := by
    have hLen : (P.relativeUseRoster node i).length = 14+P.roster.length := by
      simp only [relativeUseRoster,List.length_cons,List.length_append,List.length_ofFn]
      omega
    have hFit : 14+o.job.val < (P.relativeUseRoster node i).length := by rw [hLen]; exact Nat.add_lt_add_left o.job.isLt 14
    have he : (P.relativeUseRoster node i)[14+o.job.val]? = some P.roster[o.job] := by
      simp only [relativeUseRoster,show 14+o.job.val = 13+o.job.val+1 by omega,List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp only [List.length_append,List.length_ofFn]; omega)]
      simp only [List.length_append,List.length_ofFn,show 4+3+6=13 by decide,Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem o.job.isLt]
      rfl
    rw [List.getElem?_eq_getElem hFit,Option.some.injEq] at he
    exact he.trans o.jobRecord
  fits := o.fits
  rows := o.rows
  digits := o.digits

end CCZGlobalPreparationLayout
end QSampVerif.TriorthogonalCCZ
