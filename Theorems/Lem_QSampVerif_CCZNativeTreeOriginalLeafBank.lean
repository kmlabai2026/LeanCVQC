import Theorems.Lem_QSampVerif_CCZNativeTreeOriginalForest

set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 3400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation TrapCode PauliBinary CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The live input source set before any Section 10 instruction consists
of the original fourteen-ary leaf bank. -/
theorem cczLiveSources_nil (depth : ℕ) :
    cczLiveSources ([] : List (CCZTreeNode depth)) =
      Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩ := by
  ext a
  rcases a with l | p
  · simp [mem_cczLiveSources]
  · simp [mem_cczLiveSources]

/-- The full original selected CCZ job contributes exactly the native
tree's initial live magic factor, with each original terminal pad. -/
theorem preparedForest_cczLeafBank (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks (PreparationTreeKind.reportPerm v P.π))
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    (∏ leaf : Fin (14^depth), forestColumn F.originalWirePlacement F.preparedLeaf
      (originalCCZRosterLeaf (before := before) (after := after) leaf) x) =
    P.treeLiveAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R
      (fun l r => P.originalPacketPad (.inl (l,r)) hDigits) [] x := by
  intro F
  unfold treeLiveAmplitude
  rw [cczLiveSources_nil,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro l _
  have h := P.preparedForest_cczLeaf gates reports hDigits hSlots l x
  exact h

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
