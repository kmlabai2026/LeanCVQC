import Theorems.Lem_QSampVerif_CCZNativeNodePreparedBasis
import Theorems.Lem_QSampVerif_NativeFourForestSelection

set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 3500000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Choose an ambient representative for the outside reference by
zeroing only the current original node's own support. -/
def literalNodeOutsideAmplitude (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (outside : QState ambient) (r : P.HonestOutsideNode node m) : ℂ :=
  outside (fun a => if h : a ∉ P.honestNodeWires node m then r ⟨a,h⟩ else false)

theorem literalNodeOutsideAmplitude_word (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (outside : QState ambient) (hOutside : SupportedAwayFrom (Set.range (P.fullBankPlace node m)) outside)
    (x : Qubits ambient) :
    P.literalNodeOutsideAmplitude node m outside (P.outsideNodeWord node m x) = outside x := by
  unfold literalNodeOutsideAmplitude
  apply hOutside
  intro a ha
  have h : a ∉ P.honestNodeWires node m := by rwa [← P.fullBankPlace_range]
  exact dif_pos h

/-- Taking the outside weight uses the same original physical reference
regardless of the member choices inside the current node. -/
theorem literalNodeOutsideAmplitude_weight (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (outside : QState ambient) (hOutside : SupportedAwayFrom (Set.range (P.fullBankPlace node m)) outside) :
    (∑ r : AmbientPacketReference (P.fullBankPlace node m),
      ‖P.literalNodeOutsideAmplitude node m outside (P.fullBankOutside node m r)‖^2) =
      ∑ r : AmbientPacketReference (P.fullBankPlace node m),
        ‖outside ((ambientPacketBasis (P.fullBankPlace node m)).symm (0,r))‖^2 := by
  apply Finset.sum_congr rfl
  intro r _
  let q := P.fullBankPlace node m
  let x := (ambientPacketBasis q).symm (0,r)
  have h : (ambientPacketBasis q x).2 = r := congrArg Prod.snd (Equiv.apply_symm_apply _ _)
  have hRef : P.fullBankOutside node m r = P.outsideNodeWord node m x := by
    rw [← h]
    funext j
    exact ambientPacketBasis_unused q x _
  rw [hRef,P.literalNodeOutsideAmplitude_word node m outside hOutside x]

theorem literalNodeOutsideAmplitude_weight_agrees (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → a u = b u)
    (outside : QState ambient) (ha : SupportedAwayFrom (Set.range (P.fullBankPlace node a)) outside) :
    (∑ r : AmbientPacketReference (P.fullBankPlace node a),
      ‖P.literalNodeOutsideAmplitude node a outside (P.fullBankOutside node a r)‖^2) =
      ∑ r : AmbientPacketReference (P.fullBankPlace node b),
        ‖P.literalNodeOutsideAmplitude node b outside (P.fullBankOutside node b r)‖^2 := by
  have h := P.fullBankPlace_agrees node a b hEarlier
  have hb : SupportedAwayFrom (Set.range (P.fullBankPlace node b)) outside := h ▸ ha
  rw [P.literalNodeOutsideAmplitude_weight node a outside ha,P.literalNodeOutsideAmplitude_weight node b outside hb]
  exact congrArg (fun q : Fin (Fintype.card NativeNodeFullBank) × Fin (3*7^v) ↪ Fin ambient =>
    ∑ r : AmbientPacketReference q, ‖outside ((ambientPacketBasis q).symm (0,r))‖^2) h

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
