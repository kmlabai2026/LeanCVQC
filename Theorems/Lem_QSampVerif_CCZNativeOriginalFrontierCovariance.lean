import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryFrontier
import Theorems.Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (Q : CCZGlobalPreparationLayout v depth ambient before' after')

/-- Original auxiliary columns depend on the shared physical address,
their own original keys and their own preparation order. -/
theorem originalAuxRootColumn_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys, w.length ≤ 2) (hQ : ∀ w ∈ Q.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (job : CCZPreparedAuxJob)
    (hKey : ∀ r : Fin job.kind.logicalWires, P.originalPacketPad (.inr (node,job.nodePacket r)) hP =
      Q.originalPacketPad (.inr (node,job.nodePacket r)) hQ)
    (hOrder : P.auxOriginalOrder gates reports hP hSlots node job = Q.auxOriginalOrder gates reports hQ hSlots node job)
    (x : Qubits ambient) :
    P.auxRootColumn gates reports hP hSlots node job x = Q.auxRootColumn gates reports hQ hSlots node job x := by
  rw [P.originalAuxRootColumn_packetPad gates reports hP hSlots node job x,
    Q.originalAuxRootColumn_packetPad gates reports hQ hSlots node job x]
  have hWord (r : Fin job.kind.logicalWires) :
      P.auxPacketBasis node x (job.nodePacket r) = Q.auxPacketBasis node x (job.nodePacket r) := by
    unfold auxPacketBasis decoderPacketReport
    rw [hPlace]
  rw [hPerm,hOrder,funext hKey,funext hWord]

/-- Resampling previously used keys preserves the original pure
physical frontier when its live kept columns, future original
supplies, and disclosed packet placements agree. -/
theorem originalArbitraryFrontier_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys,w.length ≤ 2) (hQ : ∀ w ∈ Q.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (done future : List (CCZTreeNode depth))
    (left right : MagicSource depth → RegisterBasis v 3 → ℂ) (ρ ext : QState ambient)
    (hLive : ∀ a ∈ cczLiveSources done, left a = right a)
    (hKey : ∀ n ∈ future, ∀ p : CCZNodeAuxPacket, P.originalPacketPad (.inr (n,p)) hP =
      Q.originalPacketPad (.inr (n,p)) hQ)
    (hOrder : ∀ n ∈ future, ∀ a : CCZPreparedAuxJob,
      P.auxOriginalOrder gates reports hP hSlots n a = Q.auxOriginalOrder gates reports hQ hSlots n a) :
    P.originalArbitraryFrontier member gates reports hP hSlots left done future ρ ext =
      Q.originalArbitraryFrontier member gates reports hQ hSlots right done future ρ ext := by
  funext x
  unfold originalArbitraryFrontier
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro a ha
    unfold originalArbitrarySourceColumn decoderPacketReport
    rw [hLive a ha,hPlace]
  · apply congrArg (· * (ρ x * ext x))
    apply congrArg List.prod
    apply List.map_congr_left
    intro n hn
    apply Finset.prod_congr rfl
    intro a _
    exact P.originalAuxRootColumn_eq_of_physical Q hPlace hPerm gates reports hP hQ hSlots n a
      (fun r => hKey n hn (a.nodePacket r)) (hOrder n hn a) x

/-- The outside amplitude at an original node cut is independent of
every consumed child and current auxiliary pad. -/
theorem originalArbitraryFrontierOutside_eq_of_physical
    (hPlace : P.place = Q.place) (hPerm : P.π = Q.π)
    (gates reports : ℕ) (hP : ∀ w ∈ P.keys, w.length ≤ 2) (hQ : ∀ w ∈ Q.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (done future : List (CCZTreeNode depth)) (node : CCZTreeNode depth)
    (left right : MagicSource depth → RegisterBasis v 3 → ℂ) (ρ ext : QState ambient)
    (hLive : ∀ a ∈ cczLiveSources done \ node.childSources, left a = right a)
    (hKey : ∀ n ∈ future, ∀ p : CCZNodeAuxPacket, P.originalPacketPad (.inr (n,p)) hP =
      Q.originalPacketPad (.inr (n,p)) hQ)
    (hOrder : ∀ n ∈ future, ∀ a : CCZPreparedAuxJob,
      P.auxOriginalOrder gates reports hP hSlots n a = Q.auxOriginalOrder gates reports hQ hSlots n a) :
    P.originalArbitraryFrontierOutside member gates reports hP hSlots left done future node ρ ext =
      Q.originalArbitraryFrontierOutside member gates reports hQ hSlots right done future node ρ ext := by
  funext x
  unfold originalArbitraryFrontierOutside
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro a ha
    unfold originalArbitrarySourceColumn decoderPacketReport
    rw [hLive a ha,hPlace]
  · apply congrArg (· * (ρ x * ext x))
    apply congrArg List.prod
    apply List.map_congr_left
    intro n hn
    apply Finset.prod_congr rfl
    intro a _
    exact P.originalAuxRootColumn_eq_of_physical Q hPlace hPerm gates reports hP hQ hSlots n a
      (fun r => hKey n hn (a.nodePacket r)) (hOrder n hn a) x

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
