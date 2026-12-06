import Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideCoordinates
import Theorems.Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns
import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Every original uncovered magic triple and each future prepared
auxiliary supplies its own clear group to the outside pad average. -/
noncomputable def originalCCZOutsidePreparedGroup
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth} :
    (g : OriginalCCZOutsideGroup done future node) → RegisterBasis v (originalCCZOutsideGroupWidth g) → ℂ
  | .inl a => clear a.1
  | .inr (a,j) => originalAuxRootBareColumn v (P.auxOriginalOrder gates reports hDigits hSlots a.1 j) j

theorem originalCCZOutsidePreparedProduct_weight (member : CCZPublicMembers depth)
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (hClear : ∀ a ∈ cczLiveSources done \ node.childSources, nativePlainMass (clear a) = 1) :
    nativePlainMass (originalCCZOutsideBareProduct member hOrder
      (P.originalCCZOutsidePreparedGroup gates reports hDigits hSlots clear)) = 1 := by
  apply originalCCZOutsideBareProduct_weight
  rintro (a|⟨a,j⟩)
  · exact hClear a.1 a.2
  · exact originalAuxRootBareColumn_weight v (P.auxOriginalOrder gates reports hDigits hSlots a.1 j) j

/-- Applying the effective outside key at its original packet address
recovers the original physical live triples and future Four supplies,
with the same untouched exterior. -/
theorem originalCCZOutsidePreparedProduct_physical (member : CCZPublicMembers depth)
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear cipher : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (pad : CCZTreePacket depth → Pad (Positions v))
    (hLive : ∀ a ∈ cczLiveSources done \ node.childSources,
      cipher a = packetBankPadMatrix (PreparationTreeKind.reportPerm v P.π) (fun r => pad (a.packet member r)) *ᵥ clear a)
    (hFuture : ∀ n ∈ future, ∀ j : CCZNodeAuxPacket, pad (.inr (n,j)) = P.originalPacketPad (.inr (n,j)) hDigits)
    (ρ external : QState ambient) (x : Qubits ambient) :
    let E := originalCCZOutsidePacketIndex member hOrder
    let k := fun r => pad (originalCCZOutsideGroupPacket member (E.symm r))
    let π := PreparationTreeKind.reportPerm v P.π
    let q := P.originalCCZPacketPlace (originalCCZOutsidePackets member done future node)
    let ψ := originalCCZOutsideBareProduct member hOrder (P.originalCCZOutsidePreparedGroup gates reports hDigits hSlots clear)
    P.originalArbitraryFrontierOutside member gates reports hDigits hSlots cipher done future node ρ external x =
      (packetBankPadMatrix π k *ᵥ ψ) (ambientPacketBasis q x).1 * (ρ x * external x) := by
  intro E k π q ψ
  let groups := P.originalCCZOutsidePreparedGroup gates reports hDigits hSlots clear (done := done)
    (future := future) (node := node)
  let left := cczLiveSources done \ node.childSources
  let fresh (n : CCZTreeNode depth) := ∏ j : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots n j x
  have hNodeNodup : (done ++ node :: future).Nodup := hOrder ▸ cczTreeNodeOrder_nodup depth
  have hSuccNodup : (node :: future).Nodup := (List.nodup_append.mp hNodeNodup).2.1
  have hNodup : future.Nodup := (List.nodup_cons.mp hSuccNodup).2
  have hKey (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
      k (E a) = pad (originalCCZOutsideGroupPacket member a) :=
    congrArg (fun b => pad (originalCCZOutsideGroupPacket member b)) (E.symm_apply_apply a)
  have hWord (a : Σ g : OriginalCCZOutsideGroup done future node, Fin (originalCCZOutsideGroupWidth g)) :
      (ambientPacketBasis q x).1 (E a) = P.decoderPacketReport x (originalCCZOutsideGroupPacket member a) :=
    P.originalCCZOutsidePacketIndex_report member hOrder x a
  change (∏ a ∈ left, P.originalArbitrarySourceColumn member cipher a x) *
      ((future.map fresh).prod * (ρ x * external x)) =
    (packetBankPadMatrix π k *ᵥ originalCCZOutsideBareProduct member hOrder groups)
      (ambientPacketBasis q x).1 * (ρ x * external x)
  rw [originalCCZOutsideBareProduct_pad member hOrder π k groups,← mul_assoc,Fintype.prod_sum_type]
  apply congrArg (· * (ρ x * external x))
  apply congrArg₂ (· * ·)
  · rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro a _
    change cipher a.1 _ = (packetBankPadMatrix π (fun r : Fin 3 => k (E ⟨.inl a,r⟩)) *ᵥ clear a.1)
      (fun r => (ambientPacketBasis q x).1 (E ⟨.inl a,r⟩))
    rw [hLive a.1 a.2]
    simp only [hKey,hWord]
    rfl
  · rw [← List.prod_toFinset fresh hNodup,← Finset.prod_coe_sort,Fintype.prod_prod_type]
    let J : {n // n ∈ future.toFinset} ≃ {n // n ∈ future} :=
      Equiv.subtypeEquiv (Equiv.refl (CCZTreeNode depth)) (fun n => List.mem_toFinset)
    rw [← J.prod_comp]
    apply Finset.prod_congr rfl
    intro n _
    apply Finset.prod_congr rfl
    intro j _
    change P.auxRootColumn gates reports hDigits hSlots n.1 j x =
      (packetBankPadMatrix π (fun r : Fin j.kind.logicalWires => k (E ⟨.inr (J n,j),r⟩)) *ᵥ
        originalAuxRootBareColumn v (P.auxOriginalOrder gates reports hDigits hSlots n.1 j) j)
          (fun r => (ambientPacketBasis q x).1 (E ⟨.inr (J n,j),r⟩))
    rw [P.originalAuxRootColumn_packetPad gates reports hDigits hSlots n.1 j x]
    simp only [hKey,hWord]
    have hk (r : Fin j.kind.logicalWires) := hFuture n.1 (List.mem_toFinset.mp n.2) (j.nodePacket r)
    have he : (fun r : Fin j.kind.logicalWires => pad (.inr (n.1,j.nodePacket r))) =
        (fun r : Fin j.kind.logicalWires => P.originalPacketPad (.inr (n.1,j.nodePacket r)) hDigits) := funext hk
    rw [← he]
    rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
