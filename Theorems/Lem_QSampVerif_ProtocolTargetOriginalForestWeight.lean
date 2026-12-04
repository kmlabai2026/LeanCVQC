import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold
import Theorems.Lem_QSampVerif_NativePreparedBlockWeight

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 320000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ CCZInjection NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical

noncomputable section

/-- The physical Section 10 fold on the original accepted Four forest
multiplies its incoming Born mass by the weights of its CCZ roots. -/
theorem targetOriginalForest_fold_weight {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (act : TargetCCZIndex lam C → QState ambient → QState ambient)
    (result : TargetCCZIndex lam C → QState ambient) (w : TargetCCZIndex lam C → ℝ) :
    let F := B.fourReplay gates reports hSlots
    let W := targetOriginalCCZBlockWires B.place
    let seed := targetOriginalCCZBlockColumn B.place F.preparedLeaf
    (∀ i, SupportedWithin (W i) (result i)) →
    (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x)) →
    (∀ i (external : QState ambient), SupportedAwayFrom (W i) external →
      bornWeight (act i (fun x => seed i x * external x)) = w i * bornWeight (fun x => seed i x * external x)) →
    ∀ (φ history : QState ambient),
      SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) history →
      (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf F.preparedLeaf x * history x) →
      bornWeight ((targetOriginalCCZSchedule lam C).foldl (fun f j => act j f) φ) = (∏ i, w i) * bornWeight φ := by
  intro F W seed hResult hStep hWeight φ history hHistory hInput
  let roots := targetOriginalFourRoots v depth lam C
  let leaf := fun a => a ∈ Set.range roots
  let fixedW := forestSelectedWires B.place leaf
  let fixed := forestSelectedProduct B.place leaf F.preparedLeaf
  obtain ⟨hFixedDisjoint,hDisjoint⟩ := targetOriginalForest_block_disjoint B.place
  have hFixedSubset : fixedW ⊆ forestSelectedWires B.place FourRosterReplay.isPreparedLeaf := by
    rintro z ⟨a,⟨i,hi⟩,hz⟩
    exact ⟨a,hi ▸ targetOriginalFourRoots_prepared v depth lam C i,hz⟩
  have hPending (i : TargetCCZIndex lam C) : SupportedAwayFrom (W i) history := by
    apply hHistory.of_subset
    rintro z ⟨a,ha,hz⟩
    exact ⟨a,ha.1,hz⟩
  have hEmpty (f : QState ambient) : SupportedAwayFrom ∅ f := by
    intro x y h
    exact congrArg f (funext fun z => h z (Set.notMem_empty z))
  have hStep' (i : TargetCCZIndex lam C) (external : QState ambient) (h : SupportedAwayFrom (W i) external) :
      ∃ ρ : QState ambient, SupportedWithin (W i) ρ ∧ SupportedAwayFrom ∅ ρ ∧
        act i (fun x => seed i x * external x) = fun x => result i x * (ρ x * external x) := by
    obtain ⟨ρ,hScoped,hAct⟩ := hStep i external h
    exact ⟨ρ,hScoped,hEmpty ρ,hAct⟩
  have hSame : φ = fun x => fixed x * preparedBlockProduct ∅ seed result history x := by
    funext x
    rw [hInput x,targetOriginalForest_partition B.place F.preparedLeaf x]
    simp only [preparedBlockProduct,Finset.notMem_empty,if_false]
    exact mul_assoc ..
  rw [hSame]
  have hFold := fold_preparedBlockProduct_fixed_weight W ∅ fixedW fixed seed result act w hDisjoint hFixedDisjoint
    (forestSelectedProduct_within B.place leaf F.preparedLeaf) (fun _ => forestSelectedProduct_within B.place _ F.preparedLeaf)
    hResult hStep' hWeight (targetOriginalCCZSchedule lam C) (targetOriginalCCZSchedule_nodup lam C)
    ∅ (fun i _ => Finset.notMem_empty i) history (hEmpty history) (hHistory.of_subset hFixedSubset) (fun i _ => hPending i)
  rw [← List.prod_toFinset w (targetOriginalCCZSchedule_nodup lam C),targetOriginalCCZSchedule_toFinset] at hFold
  exact hFold

end

end QSampVerif
