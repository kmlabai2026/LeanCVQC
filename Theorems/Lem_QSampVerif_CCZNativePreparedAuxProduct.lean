import Theorems.Lem_QSampVerif_CCZNativePreparedAuxColumns
import Theorems.Lem_QSampVerif_CCZNativeTreeRosterReplay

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

private theorem plus_outer_seed (j : Fin 5) (b : Bool) :
    outerResourceSeed (cczOuterPreparationSplit.symm (.inl j)) b = QAlgorithms.hadamard b false := by
  have hb : (cczOuterPreparationSplit.symm (.inl j)).val < 5 := j.isLt
  rw [outerResourceSeed,if_pos hb]

private theorem zero_outer_seed (j : Fin 9) :
    (fun b (_ : Unit) => outerResourceSeed (cczOuterPreparationSplit.symm (.inr j)) b) =
      fun (b : Bool) (_ : Unit) => if b = false then (1 : ℂ) else 0 := by
  have hb : ¬ (cczOuterPreparationSplit.symm (.inr j)).val < 5 := by change ¬ 5+j.val < 5; omega
  funext b u
  rw [outerResourceSeed,if_neg hb]
  cases b <;> simp

private theorem preparedAux_gadget_packet (i : Fin 14) (g : Fin 3) (e : GadgetEndpoint 2) :
    CCZPreparedAuxJob.nodePacket (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
      (PreparationTreeKind.cnotGadgetEndpoints e) = CCZNodeAuxPacket.gadget i g e := by
  change CCZNodeAuxPacket.gadget ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm
    (finProdFinEquiv (i,g))).1 ((finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm
    (finProdFinEquiv (i,g))).2 (PreparationTreeKind.cnotGadgetEndpoints.symm (PreparationTreeKind.cnotGadgetEndpoints e)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- The exact fresh input product of a Section 10 node is the product of
its 271 original selected Four roots. Each decorated CNOT resource
contributes both of its routed members with the original order bit. -/
theorem auxRootProduct_eq_postFour
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (x : Qubits ambient) :
    let K a := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) :=
      P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
    (∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) =
      P.postFourOuter node π K x * P.postFourSyndrome node π K x * P.postFourHadamards node π K x *
      ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, P.placedDecoratedMember node π K i g m (order i g) x) *
        P.placedLowerZeroPackets node π K i g x := by
  intro K π order
  let F (a : CCZPreparedAuxJob) := P.auxRootColumn gates reports hDigits hSlots node a x
  let Z (a : CCZNodeAuxPacket) := cipherBasis v π (K a) false (P.auxPacketBasis node x a)
  let L (a : CCZNodeAuxPacket) := encrypt π (K a) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false))
    (P.auxPacketBasis node x a) ()
  let Zo := ∏ r : Fin 3, ∏ j : Fin 9, Z (CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inr j)))
  let Po := ∏ r : Fin 3, ∏ j : Fin 5, L (CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inl j)))
  let Zs := ∏ r : Fin 3, ∏ j : Fin 9, Z (CCZNodeAuxPacket.checkZ r j)
  let Ps := ∏ r : Fin 3, ∏ j : Fin 3, L (CCZNodeAuxPacket.checkX r j)
  let lowers := ∏ i : Fin 14, ∏ g : Fin 3, P.placedLowerZeroPackets node π K i g x
  let gadgets := ∏ i : Fin 14, ∏ g : Fin 3, ∏ m : Bool, P.placedDecoratedMember node π K i g m (order i g) x
  have hZeroJob (j : Fin 138) :
      F (.inl j) = Z (cczPreparedAuxPacketEquiv.symm (.inl j)) :=
    P.auxRootColumn_zero gates reports hDigits hSlots node j x
  have hPlusJob (j : Fin 24) :
      F (.inr (.inl j)) = L (cczPreparedAuxPacketEquiv.symm (.inr (.inl j))) :=
    P.auxRootColumn_plus gates reports hDigits hSlots node j x
  have hZero : (∏ j : Fin 138, F (.inl j)) = Zo * (Zs * lowers) := by
    rw [← Equiv.prod_comp cczZeroPreparationIndex (fun j => F (.inl j)),Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [Fintype.prod_prod_type,hZeroJob,cczPreparedAuxPacket_outerZero,cczPreparedAuxPacket_syndromeZero,
      cczPreparedAuxPacket_lowerZero]
    rfl
  have hPlus : (∏ j : Fin 24, F (.inr (.inl j))) = Po * Ps := by
    rw [← Equiv.prod_comp cczPlusPreparationIndex (fun j => F (.inr (.inl j))),Fintype.prod_sum_type]
    simp only [Fintype.prod_prod_type,hPlusJob,cczPreparedAuxPacket_outerPlus,cczPreparedAuxPacket_syndromePlus]
    rfl
  have hH : (∏ j : Fin 67, F (.inr (.inr (.inl j)))) = P.postFourHadamards node π K x := by
    unfold postFourHadamards
    apply Finset.prod_congr rfl
    intro j _
    exact P.auxRootColumn_hadamard gates reports hDigits hSlots node j x
  have hGadget : (∏ j : Fin 42, F (.inr (.inr (.inr j)))) = gadgets := by
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (fun j => F (.inr (.inr (.inr j)))),
      Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro g _
    have h := P.auxRootColumn_cnotPair gates reports hDigits hSlots node (finProdFinEquiv (i,g)) x
    simpa only [placedDecoratedMember,preparedAux_gadget_packet] using h
  have hOuter : P.postFourOuter node π K x = Po * Zo := by
    unfold postFourOuter
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42),Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    let row (r : Fin 3) (i : Fin 14) :=
      encrypt π (K (CCZNodeAuxPacket.outer r i)) (encodeWithTraps v (fun b (_ : Unit) => outerResourceSeed i b))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.outer r i)) ()
    have hRow (r : Fin 3) : (∏ i : Fin 14, row r i) =
        (∏ j : Fin 5, L (CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inl j)))) *
        (∏ j : Fin 9, Z (CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inr j)))) := by
      rw [← Equiv.prod_comp cczOuterPreparationSplit.symm (row r),Fintype.prod_sum_type]
      unfold row L Z cipherBasis
      simp only [plus_outer_seed,zero_outer_seed]
    change (∏ r : Fin 3, ∏ i : Fin 14, row r i) = _
    simp_rw [hRow,Finset.prod_mul_distrib]
    rfl
  have hSyndrome : P.postFourSyndrome node π K x = Ps * Zs := rfl
  have hTail : (∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, P.placedDecoratedMember node π K i g m (order i g) x) *
      P.placedLowerZeroPackets node π K i g x) = gadgets * lowers := by
    simp_rw [Finset.prod_mul_distrib]
    rfl
  change (∏ a : CCZPreparedAuxJob, F a) = _
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,hZero,hPlus,hH,hGadget,hOuter,hSyndrome,hTail]
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
