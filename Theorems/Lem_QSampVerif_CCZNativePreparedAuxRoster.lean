import Theorems.Lem_QSampVerif_CCZNativePreparedAuxChart

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 5300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

namespace CCZPreparedAuxJob

theorem index_injective : Function.Injective index := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with a | (a | (a | a)) <;> rcases b with b | (b | (b | b))
  all_goals
    have ha := a.isLt
    have hb := b.isLt
    simp only [index,packet,CCZPreparedAuxPacket.job] at hv
  all_goals try omega
  · exact congrArg Sum.inl (Fin.ext hv)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

theorem index_surjective : Function.Surjective index := by
  obtain ⟨e⟩ : Nonempty (CCZPreparedAuxJob ≃ Fin cczDistillationNodeJobs.length) := by
    apply Fintype.card_eq.mp
    simp [CCZPreparedAuxJob,Fintype.card_sum,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
  have h : Function.Injective (index ∘ e.symm) := index_injective.comp e.symm.injective
  intro j
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective h j
  exact ⟨e.symm k,hk⟩

end CCZPreparedAuxJob

theorem cczTreeNodeOrdinal_surjective (depth : ℕ) : Function.Surjective (cczTreeNodeOrdinal (depth := depth)) := by
  intro i
  have h : i.val < (cczTreeNodeOrder depth).length := i.isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  refine ⟨(cczTreeNodeOrder depth)[i.val]'h,Fin.ext ?_⟩
  exact (cczTreeNodeOrder_nodup depth).idxOf_getElem i.val h

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem auxRoot_jobVal (a : CCZTreeNode depth × CCZPreparedAuxJob) :
    (auxRoot (before := before) (after := after) a.1 a.2).1.val =
      before.length+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.1).val+a.2.index.val := by
  change (auxJob (before := before) (after := after) a.1 a.2).val = _
  rw [auxJob,cczGlobalAuxJob_val]
  simp only [cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,CCZPreparedAuxJob.index]

private theorem auxRoot_injective :
    Function.Injective (fun a : CCZTreeNode depth × CCZPreparedAuxJob =>
      auxRoot (before := before) (after := after) a.1 a.2) := by
  intro a b h
  have hj := congrArg (fun q => q.1.val) h
  rw [auxRoot_jobVal,auxRoot_jobVal] at hj
  have ha := a.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hb := b.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hn : (cczTreeNodeOrdinal a.1).val = (cczTreeNodeOrdinal b.1).val := by omega
  have hr : a.2.index.val = b.2.index.val := by omega
  exact Prod.ext (cczTreeNodeOrdinal_injective depth (Fin.ext hn)) (CCZPreparedAuxJob.index_injective (Fin.ext hr))

/-- Exactly the live Four roots belonging to the Section 10 node
auxiliaries, after the original Section 11 target resource jobs. -/
def isTreeAuxRoot (a : Σ j : Fin (cczGlobalJobs depth before after).length,
    Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) : Prop :=
  FourRosterReplay.isPreparedLeaf a ∧ before.length+cczEvaluationJobs.length ≤ a.1.val ∧
    a.1.val < before.length+cczEvaluationJobs.length+271*cczDistillationNodes depth

private theorem fin_heq {m n : ℕ} (h : m = n) (a : Fin m) (b : Fin n) (hv : a.val = b.val) : HEq a b := by
  subst n
  exact heq_of_eq (Fin.ext hv)

private theorem auxRoot_mem_iff (a : Σ j : Fin (cczGlobalJobs depth before after).length,
    Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :
    isTreeAuxRoot a ↔ ∃ z : CCZTreeNode depth × CCZPreparedAuxJob,
      auxRoot (before := before) (after := after) z.1 z.2 = a := by
  constructor
  · rintro ⟨hPrepared,hLow,hHigh⟩
    let offset := before.length+cczEvaluationJobs.length
    let t := a.1.val-offset
    have ht : t < 271*cczDistillationNodes depth := by dsimp [t,offset] at *; omega
    have hn : t/271 < cczDistillationNodes depth := (Nat.div_lt_iff_lt_mul (by decide : 0 < 271)).2 (by omega)
    have hm : t%271 < cczDistillationNodeJobs.length := by
      rw [CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
      exact Nat.mod_lt _ (by decide)
    obtain ⟨node,hNode⟩ := cczTreeNodeOrdinal_surjective depth ⟨t/271,hn⟩
    obtain ⟨job,hJob⟩ := CCZPreparedAuxJob.index_surjective ⟨t%271,hm⟩
    let z := (node,job)
    have hIndex : (auxRoot (before := before) (after := after) z.1 z.2).1 = a.1 := by
      apply Fin.ext
      rw [auxRoot_jobVal]
      change offset+271*(cczTreeNodeOrdinal node).val+job.index.val = a.1.val
      rw [hNode,hJob]
      have hT := Nat.mod_add_div t 271
      change offset+271*(t/271)+t%271 = a.1.val
      dsimp [t,offset] at *
      omega
    have hKind : (cczGlobalJobs depth before after)[a.1] = job.kind :=
      (congrArg (cczGlobalJobs depth before after).get hIndex).symm.trans (auxJob_kind node job)
    have hNo : (cczGlobalJobs depth before after)[a.1] ≠ .ccz := by
      rw [hKind]
      rcases job with j | (j | (j | j)) <;> intro h <;> cases h
    have hFirst := hPrepared.resolve_left hNo
    refine ⟨z,Sigma.ext hIndex ?_⟩
    apply fin_heq (congrArg (fun j : Fin (cczGlobalJobs depth before after).length =>
      (cczGlobalJobs depth before after)[j].realCopies depth) hIndex)
    exact hFirst.symm
  · rintro ⟨z,rfl⟩
    refine ⟨Or.inr rfl,?_,?_⟩
    · rw [auxRoot_jobVal]
      omega
    · rw [auxRoot_jobVal]
      have hm := z.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
      have hn := (cczTreeNodeOrdinal z.1).isLt
      omega

/-- Every originally selected auxiliary Four root occurs once, in the
same public order of node and original job used by the evaluator. -/
theorem selectedAuxRoster_product_of_columns (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : ∀ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth) →
        (Fin ((cczGlobalJobs depth before after)[j].resourceRows v) → ZMod 2) → ℂ)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot columns x =
      ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob,
        forestColumn F.originalWirePlacement columns
          (auxRoot (before := before) (after := after) node job) x := by
  intro F
  let chart : CCZTreeNode depth × CCZPreparedAuxJob ↪ (Σ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
    ⟨fun z => auxRoot (before := before) (after := after) z.1 z.2,auxRoot_injective⟩
  have hFilter : Finset.univ.filter isTreeAuxRoot = Finset.univ.map chart := by
    ext a
    rw [Finset.mem_filter,Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    exact auxRoot_mem_iff a
  unfold forestSelectedProduct
  rw [hFilter,Finset.prod_map,Fintype.prod_prod_type]
  rfl

theorem selectedAuxRoster_product (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x =
      ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob,
        forestColumn F.originalWirePlacement F.preparedLeaf
          (auxRoot (before := before) (after := after) node job) x :=
  P.selectedAuxRoster_product_of_columns gates reports hDigits hSlots
    (P.fourRosterReplay gates reports hDigits hSlots).preparedLeaf x

end CCZGlobalPreparationLayout

end

end QSampVerif.TriorthogonalCCZ
