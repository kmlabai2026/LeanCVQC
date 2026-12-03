import Theorems.Lem_QSampVerif_CCZNativeTreeRootFactor
import Theorems.Lem_QSampVerif_CCZNativeTreeOriginalLeaves
import Theorems.Lem_QSampVerif_RSPIdealRoutedComputation

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The physical continuation chart on the three authenticated root
packets, in the standard prepared CCZ row order. -/
noncomputable def retainedCCZTreeWires :
    Fin (PreparationTreeKind.ccz.resourceRows v) ↪ Fin ambient where
  toFun r := let a := (PreparationTreeKind.ccz.flattenedResource v).symm r
    P.place (node.retainedPacket member a.1,finProdFinEquiv a.2)
  inj' := by
    intro r s he
    let e := PreparationTreeKind.ccz.flattenedResource v
    have hp := P.place.injective he
    apply e.symm.injective
    exact Prod.ext
      (CCZNodeAuxPacket.retained_injective _ (congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst hp))))
      (finProdFinEquiv.injective (congrArg Prod.snd hp))

theorem retainedCCZTreeWires_at (r : Fin 3) (p : Positions v) :
    P.retainedCCZTreeWires node member (PreparationTreeKind.ccz.flattenedResource v (r,p)) =
      P.place (node.retainedPacket member r,finProdFinEquiv p) := by
  let e := PreparationTreeKind.ccz.flattenedResource v
  change P.place (node.retainedPacket member (e.symm (e (r,p))).1,finProdFinEquiv (e.symm (e (r,p))).2) = _
  rw [Equiv.symm_apply_apply]

private theorem root_packet_not_retired (h : 0 < depth) (r : Fin 3) (p : CCZTreeNode depth) :
    (cczTreeRoot h).retainedPacket member r ∉ p.retiredNodePackets member := by
  rintro ⟨he,hn⟩
  rcases he with ⟨a,ha⟩ | ⟨⟨i,t⟩,ht⟩
  · have hp : p = cczTreeRoot h := congrArg Prod.fst (Sum.inr.inj ha)
    subst p
    exact hn ⟨r,rfl⟩
  · change p.childPacket member i t = (cczTreeRoot h).retainedPacket member r at ht
    rw [← p.childSource_packet member i t] at ht
    have hSource : p.childSource i = Sum.inr (cczTreeRoot h) := by
      rcases he : p.childSource i with l | q
      · rw [he] at ht
        cases ht
      · rw [he] at ht
        exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj ht))
    have hd := CCZTreeNode.childInternal_level hSource
    change 0 = p.1.val+1 at hd
    omega

noncomputable def physicalAuthenticatedCCZColumn (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) :
    QState (PreparationTreeKind.ccz.resourceRows v) :=
  authenticatedMagicColumn π k ∘ PreparationTreeKind.ccz.resourceReportEquiv v

theorem physicalAuthenticatedCCZColumn_weight (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) :
    bornWeight (physicalAuthenticatedCCZColumn π k) = 1 := by
  let f (a : RegisterBasis v 3) := ‖authenticatedMagicColumn π k a‖^2
  change (∑ x, f (PreparationTreeKind.ccz.resourceReportEquiv v x)) = 1
  exact (Equiv.sum_comp (PreparationTreeKind.ccz.resourceReportEquiv v) f).trans (authenticatedMagicColumn_weight π k)

variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : ∀ n, HonestPlacedNodeReplay (v:=v) n member split tr π)
variable (leafKeys : Fin (14^depth) → RegisterKeys v 3)

/-- Trace the actual retired record coordinates on a complete strict
Section 10 history. The continuation sees pure keyed magic multiplied by
the exact original branch Born weight. -/
theorem honestTreePrefix_root_density (h : 0 < depth) (external : QState ambient) (hExternal : P.TreeExternal member external)
    (hKeys : ∀ n i, childInitialKeys n member split tr π (R n) i =
      treeSourceKeys member split tr π R leafKeys (n.childSource i)) :
    let order := cczTreeNodeOrder depth
    let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
    let output := P.honestTreePrefix member split tr π R order.length initial
    let root := cczTreeRoot h
    let e := P.retainedCCZTreeWires root member
    let ket := physicalAuthenticatedCCZColumn π ((R root).final ∘ firstCandidateAddress)
    referenceMarginal e (Matrix.vecMulVec output (star output)) =
      (bornWeight output : ℂ) • Matrix.vecMulVec ket (star ket) := by
  intro order initial output root e ket
  obtain ⟨ρ,hρ,hOut⟩ := P.honestTreePrefix_root_factor member split tr π R leafKeys h external hExternal hKeys
  let rest (x : Qubits ambient) := ρ x * external x
  apply referenceMarginal_of_product e ket rest output ?_ ?_ (physicalAuthenticatedCCZColumn_weight π _)
  · intro x
    have hKet : P.honestNodeKeptColumn root member split tr π (R root) x = ket (x ∘ e) := by
      unfold honestNodeKeptColumn ket physicalAuthenticatedCCZColumn
      apply congrArg (authenticatedMagicColumn π ((R root).final ∘ firstCandidateAddress))
      funext r p
      change packetBit (x (P.place (root.retainedPacket member r,finProdFinEquiv p))) =
        packetBit (x (e (PreparationTreeKind.ccz.flattenedResource v (r,p))))
      exact congrArg (fun j : Fin ambient => packetBit (x j)) (P.retainedCCZTreeWires_at root member r p).symm
    exact (congrFun hOut x).trans (congrArg (fun a : ℂ => a * rest x) hKet)
  · intro x i b
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective i
    have ha : e (PreparationTreeKind.ccz.flattenedResource v (r,p)) =
        P.place (root.retainedPacket member r,finProdFinEquiv p) :=
      P.retainedCCZTreeWires_at root member r p
    rw [ha]
    apply congrArg₂ (· * ·)
    · apply hρ
      intro n _ q j hq
      apply Function.update_of_ne
      intro he
      have hq' := congrArg Prod.fst (P.place.injective he)
      change q = root.retainedPacket member r at hq'
      exact root_packet_not_retired member h r n (hq' ▸ hq)
    · apply hExternal root
      intro j hj
      apply Function.update_of_ne
      intro he
      exact hj ⟨root.retainedPacket member r,finProdFinEquiv p,root.owned_mem_honestNodePackets member _,he.symm⟩

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
