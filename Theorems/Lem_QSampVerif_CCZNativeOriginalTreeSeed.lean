import Theorems.Lem_QSampVerif_CCZNativePreparedAuxProduct
import Theorems.Lem_QSampVerif_CCZNativePreparedAuxRoster
import Theorems.Lem_QSampVerif_CCZNativeTreePreparedBlock

set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 6000000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks (PreparationTreeKind.reportPerm v P.π))

def auxNodeOriginalOrder (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) : Bool :=
  P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))

/-- The entire original node-auxiliary portion of the selected roster
equals the fresh ingredients of the native bottom-up tree. -/
theorem selectedAuxRoster_treeFresh
    (hBasic : ∀ n, PostFourBasicPads n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hCtrl : ∀ n, nativeControlledRootPadChart n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hInactive : ∀ n i x, (R n).inactive i (P.placedInactiveAux n member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember n (PreparationTreeKind.reportPerm v P.π)
        (fun a => P.originalPacketPad (.inr (n,a)) hDigits) i g (!(member n i g)) ((R n).order i g) x)
    (hOrder : ∀ n i g, (R n).order i g = P.auxNodeOriginalOrder gates reports hDigits hSlots n i g)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x =
      P.treeFreshAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R (cczTreeNodeOrder depth) x := by
  intro F
  rw [P.selectedAuxRoster_product gates reports hDigits hSlots]
  let fresh (n : CCZTreeNode depth) := P.honestPlacedNodeFresh n member split tracks (PreparationTreeKind.reportPerm v P.π) (R n) x
  have hFresh (n : CCZTreeNode depth) :
      (∏ j : CCZPreparedAuxJob, forestColumn F.originalWirePlacement F.preparedLeaf
        (auxRoot (before := before) (after := after) n j) x) = fresh n := by
    have h1 := P.auxRootProduct_eq_postFour gates reports hDigits hSlots n x
    have h2 := P.preparedNodeFresh_all_original_jobs n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits) (hBasic n) (hCtrl n) (hInactive n) x
    simp only [hOrder] at h2
    exact h1.trans h2.symm
  simp only [hFresh]
  unfold treeFreshAmplitude
  have hEnum : (cczTreeNodeOrder depth).toFinset = Finset.univ := by
    ext n
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cczTreeNodeOrder_mem n
  change (∏ n, fresh n) = ((cczTreeNodeOrder depth).map fresh).prod
  rw [← List.prod_toFinset fresh (cczTreeNodeOrder_nodup depth),hEnum]

private def cczLeafIndex (depth : ℕ) :
    Fin (14^depth) ↪ (Σ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
  ⟨originalCCZRosterLeaf (before := before) (after := after),fun _ _ h =>
    Fin.ext (congrArg (fun a => a.2.val) h)⟩

private theorem mem_classical_filter_univ {J : Type*} [Fintype J] (p : J → Prop) (a : J) :
    a ∈ @Finset.filter _ p (fun b => Classical.propDecidable (p b)) Finset.univ ↔ p a :=
  (@Finset.mem_filter _ p (fun b => Classical.propDecidable (p b)) Finset.univ a).trans
    (by simp only [Finset.mem_univ,true_and])

private theorem cczLeafSet :
    @Finset.filter
        (PreparationRosterLeaf depth (cczGlobalJobs depth before after))
        (fun a => a.1 = cczGlobalLeafJob depth before after)
        (fun a => Classical.propDecidable (a.1 = cczGlobalLeafJob depth before after)) Finset.univ =
      Finset.univ.map (cczLeafIndex (before := before) (after := after) depth) := by
  ext a
  rw [mem_classical_filter_univ,Finset.mem_map]
  simp only [Finset.mem_univ,true_and]
  constructor
  · obtain ⟨j,l⟩ := a
    change j = cczGlobalLeafJob depth before after → _
    intro hj
    subst j
    let rootJob := cczGlobalLeafJob depth before after
    let hCount : 14^depth = ((cczGlobalJobs depth before after)[rootJob]).realCopies depth :=
      congrArg (fun k => k.realCopies depth) (cczGlobalLeafJob_kind depth before after).symm
    refine ⟨Fin.cast hCount.symm l,?_⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Fin.ext
    rfl
  · rintro ⟨l,rfl⟩
    rfl

private abbrev RosterColumns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

/-- Separate the original CCZ input bank, each node's Four auxiliaries,
and the untouched target auxiliaries on their common original roster. -/
theorem selectedCCZInterval_partition
    (columns : RosterColumns v depth (cczGlobalJobs depth before after)) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let kept (a : PreparationRosterLeaf depth (cczGlobalJobs depth before after)) :=
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    let width := (gatePreparationJobs (cczDistillationNodes depth) true).length
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width) columns x =
      forestSelectedProduct F.originalWirePlacement (fun a => a.1 = cczGlobalLeafJob depth before after) columns x *
      forestSelectedProduct F.originalWirePlacement isTreeAuxRoot columns x *
      forestSelectedProduct F.originalWirePlacement kept columns x := by
  intro F kept width
  let all (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
    FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width
  let magic (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) := a.1 = cczGlobalLeafJob depth before after
  let treeAux := isTreeAuxRoot (before := before) (after := after) (depth := depth)
  let M := @Finset.filter _ magic (fun a => Classical.propDecidable (magic a)) Finset.univ
  let A := @Finset.filter _ treeAux (fun a => Classical.propDecidable (treeAux a)) Finset.univ
  let K := @Finset.filter _ kept (fun a => Classical.propDecidable (kept a)) Finset.univ
  have hLen (n : ℕ) : (List.replicate n cczDistillationNodeJobs).flatten.length = n*271 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,
        CCZPreparedAuxPacket.cczDistillationNodeJobs_length,Nat.add_comm]
  have hWidth : width = cczEvaluationJobs.length+271*cczDistillationNodes depth := by
    dsimp only [width,gatePreparationJobs,if_true,List.length_append]
    rw [List.length_append,hLen,Nat.mul_comm]
  have hParts : @Finset.filter _ all (fun a => Classical.propDecidable (all a)) Finset.univ = M ∪ A ∪ K := by
    ext a
    simp only [M,A,K,treeAux,mem_classical_filter_univ,Finset.mem_union]
    unfold all magic kept isTreeAuxRoot
    rw [hWidth]
    have hBound : 0 < cczEvaluationJobs.length := by decide
    have hIndex : a.1 = cczGlobalLeafJob depth before after ↔ a.1.val = before.length :=
      ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    constructor
    · rintro ⟨hS,hL,hR⟩
      by_cases hZero : a.1.val = before.length
      · exact Or.inl (Or.inl (hIndex.mpr hZero))
      · by_cases hLow : a.1.val < before.length+cczEvaluationJobs.length
        · exact Or.inr ⟨hS,by omega,hLow⟩
        · exact Or.inl (Or.inr ⟨hS,by omega,by omega⟩)
    · rintro ((hMagic | hAux) | hKept)
      · have hTrue : FourRosterReplay.isPreparedLeaf a := Or.inl (by
          exact (congrArg (cczGlobalJobs depth before after).get hMagic).trans
              (cczGlobalLeafJob_kind depth before after))
        have hZero := hIndex.mp hMagic
        exact ⟨hTrue,by omega,by omega⟩
      · exact ⟨hAux.1,by omega,by have := hAux.2.2; omega⟩
      · exact ⟨hKept.1,by omega,by omega⟩
  have hMA : Disjoint M A := by
    apply Finset.disjoint_left.mpr
    intro a hm ha
    have hLow := ((mem_classical_filter_univ treeAux a).mp ha).2.1
    have hZero : a.1.val = before.length := congrArg Fin.val ((mem_classical_filter_univ magic a).mp hm)
    have hSize : 0 < cczEvaluationJobs.length := by decide
    omega
  have hMK : Disjoint (M ∪ A) K := by
    apply Finset.disjoint_left.mpr
    intro a ha hk
    have hKeep := (mem_classical_filter_univ kept a).mp hk
    have hNear := hKeep.2
    change before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length at hNear
    rcases Finset.mem_union.mp ha with hm | ha
    · have hZero : a.1.val = before.length := congrArg Fin.val ((mem_classical_filter_univ magic a).mp hm)
      omega
    · have hLow := ((mem_classical_filter_univ treeAux a).mp ha).2.1
      omega
  let col := fun a => forestColumn F.originalWirePlacement columns a x
  change (∏ a ∈ @Finset.filter _ all (fun a => Classical.propDecidable (all a)) Finset.univ, col a) = _
  rw [hParts,Finset.prod_union hMK,Finset.prod_union hMA]
  unfold forestSelectedProduct
  rfl

/-- All original CCZ leaf columns in a block, read in physical
three-packet coordinates, with arbitrary complex amplitudes. -/
theorem selectedCCZLeafRoster_packetProduct
    (columns : RosterColumns v depth (cczGlobalJobs depth before after)) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement (fun a => a.1 = cczGlobalLeafJob depth before after) columns x =
      ∏ leaf : Fin (14^depth),
        originalCCZLeafPacketColumn columns leaf (fun r => P.decoderPacketReport x (.inl (leaf,r))) := by
  intro F
  unfold forestSelectedProduct
  rw [cczLeafSet (before := before) (after := after) (depth := depth),Finset.prod_map]
  apply Finset.prod_congr rfl
  intro leaf _
  exact P.originalCCZLeafPacketColumn_placed gates reports hDigits hSlots columns leaf x

/-- The root's full original prepared block splits into its exact
analytic tree seed and the still-unopened future target resources. -/
theorem selectedCCZInterval_treeSeed
    (hBasic : ∀ n, PostFourBasicPads n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hCtrl : ∀ n, nativeControlledRootPadChart n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hInactive : ∀ n i x, (R n).inactive i (P.placedInactiveAux n member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember n (PreparationTreeKind.reportPerm v P.π)
        (fun a => P.originalPacketPad (.inr (n,a)) hDigits) i g (!(member n i g)) ((R n).order i g) x)
    (hOrder : ∀ n i g, (R n).order i g = P.auxNodeOriginalOrder gates reports hDigits hSlots n i g)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let kept (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    let width := (gatePreparationJobs (cczDistillationNodes depth) true).length
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width) F.preparedLeaf x =
      P.physicalRootSeed member split tracks (PreparationTreeKind.reportPerm v P.π) R
        (fun l r => P.originalPacketPad (.inl (l,r)) hDigits) x *
      forestSelectedProduct F.originalWirePlacement kept F.preparedLeaf x := by
  intro F kept width
  have hPartition := P.selectedCCZInterval_partition gates reports hDigits hSlots F.preparedLeaf x
  dsimp only at hPartition
  have hMagic : forestSelectedProduct F.originalWirePlacement
      (fun a => a.1 = cczGlobalLeafJob depth before after) F.preparedLeaf x = P.treeLiveAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R
      (fun l r => P.originalPacketPad (.inl (l,r)) hDigits) [] x := by
    unfold forestSelectedProduct
    rw [cczLeafSet (before := before) (after := after) (depth := depth),Finset.prod_map]
    exact P.preparedForest_cczLeafBank gates reports hDigits hSlots member split tracks R x
  have hAux : forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x = P.treeFreshAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R
      (cczTreeNodeOrder depth) x := P.selectedAuxRoster_treeFresh gates reports hDigits hSlots member split tracks R
        hBasic hCtrl hInactive hOrder x
  rw [hPartition,hMagic,hAux]
  rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
