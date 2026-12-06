import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellRow
import Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedNextKet
import Theorems.Lem_QSampVerif_CCZNativeOriginalAdaptivePlacedReference

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Lower := SyndromeRetiredBank
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

/-- Reinstall a physical retired ciphertext record and contract the
exact unused prepared packet basis into the common ambient operator. -/
noncomputable def originalNodeFrontierAmbientOperator {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i : Inactive v) (l : Lower v) (a : Alt v) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let M := P.originalNodeRetiredParentAmbient node member split tr (records,tail,i,l) K
  let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr (records,tail,i,l)
    (normalizedBasisForFrontier a)
  M * D

/-- On the next forest chart the complete outgoing density is the
positive sum of original physical columns with the same carried
exterior used in their reference charge. -/
theorem originalNodeFrontierParentRow_as_nextKet {n roles later : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i : Inactive v) (l : Lower v) (parent : RegisterBasis v 3 → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external χ : QState ambient)
    (all : Placed v roles ambient) (next : Placed v later ambient)
    (hSubset : Set.range next ⊆ Set.range all)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (ξ : AmbientPacketReference all → ℂ)
    (hKet : P.originalArbitraryFrontier member gates reports hDigits hSlots
      (Function.update column (.inr node) parent) (done ++ [node]) future ρ external =
      fun x => χ x * ξ (ambientPacketBasis all x).2) :
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next (records,tail,i,l) ξ
    P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
      parent column done future ρ external =
      ∑ a : Alt v, amplitudeDensity (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a *ᵥ
        (fun x => χ x * ξ' (ambientPacketBasis next x).2)) := by
  intro ξ'
  unfold originalNodeFrontierParentRow
  dsimp only
  rw [hKet]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg amplitudeDensity
  exact P.originalNodeRetiredParentAmbient_nextKet node member split tr all next hSubset hRetired (records,tail,i,l)
    ξ χ a (P.originalNodeFrontierBellOuter node member split tr records Q i l)

/-- The physical budget sums exactly the same outgoing ambient
operators and exterior column as the outgoing ket expansion. -/
theorem originalNodePlacedFrontierBellCharge_eq_refMass {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i : Inactive v) (l : Lower v)
    (all : Placed v roles ambient) (next : Placed v later ambient) (ξ : AmbientPacketReference all → ℂ) :
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next (records,tail,i,l) ξ
    let Ω := (liveReference (RegisterBasis v later) (amplitudeDensity ξ')).submatrix (ambientPacketBasis next) (ambientPacketBasis next)
    P.originalNodePlacedFrontierBellCharge node member split tr all next ξ records tail Q i l =
      ∑ a : Alt v, refMass Ω (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a) := rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
