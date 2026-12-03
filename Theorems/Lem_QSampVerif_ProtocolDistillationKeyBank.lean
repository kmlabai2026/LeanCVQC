import Theorems.Lem_QSampVerif_NativeDistillationKeyColumn

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.PreparationLeafPlacement

open QAlgorithms QAlgorithms.Complexity Distillation

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

/-- Use the same wire table and matching Pauli slice as the selected
resource record. In particular, neither bank is renumbered at handoff. -/
noncomputable def distillationBank (keys : List Str) : List (Str × List Str) :=
  let copies := mbqcVerifierCopies 0 0 sourceRounds plans
  List.ofFn fun j : Fin L.selected.length =>
    (wireList (List.ofFn fun r : Fin (k.resourceRows v) => L.placement (j,r)),
      (keys.drop (mbqcTerminalKeyIndex copies (L.copyIndex j).val 0)).take (k.resourceRows v))

@[simp] theorem distillationBank_length (keys : List Str) :
    (L.distillationBank keys).length = L.selected.length := List.length_ofFn

/-- The typed terminal pads are read directly from the serialized private
bank in the accepted preparation handoff. -/
theorem distillationBank_encode (keys : List Str) :
    distillationKeyRecords (L.distillationBank keys) =
      tup (preparationSelectedRunBank k v base L.first (mbqcVerifierCopies 0 0 sourceRounds plans) keys L.selected) := by
  apply congrArg tup
  apply List.ext_getElem
  · simp [preparationSelectedRunBank]
  · intro i hi hj
    let j : Fin L.selected.length := ⟨i,by simpa only [List.length_map,distillationBank_length] using hi⟩
    rw [List.getElem_map]
    have hI : i < (L.distillationBank keys).length := by
      simpa only [L.distillationBank_length] using j.isLt
    change tup [((L.distillationBank keys)[i]'hI).1,
      tup ((L.distillationBank keys)[i]'hI).2] = _
    simp only [distillationBank,List.getElem_ofFn]
    exact (L.record_eq keys j).symm

private theorem distillationBank_enough (keys : List Str)
    (hKeys : ∀ j : Fin L.selected.length,
      mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) :
    ∀ leaf ∈ L.distillationBank keys, k.resourceRows v ≤ leaf.2.length := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  change k.resourceRows v ≤ ((keys.drop
    (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0)).take (k.resourceRows v)).length
  rw [List.length_take,List.length_drop,Nat.min_eq_left]
  exact Nat.le_sub_of_add_le' (hKeys j)

private theorem distillationBank_digits (keys : List Str) (hKeys : ∀ w ∈ keys, w.length ≤ 2) :
    ∀ leaf ∈ L.distillationBank keys, ∀ w ∈ leaf.2, w.length ≤ 2 := by
  intro leaf hLeaf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hLeaf
  intro w hw
  exact hKeys w (List.mem_of_mem_drop (List.mem_of_mem_take hw))

/-- Replay the live X/Z pad at any coordinate of a selected subtree using
the terminal records actually emitted by MBQC. -/
theorem distillationKeyColumnFromRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
      (L : PreparationLeafPlacement k v base ambient sourceRounds plans) (keys : List Str)
      (pattern : Fin (k.resourceRows v) → Bool) (first height : ℕ) (i : Fin (k.resourceRows v)),
      first+4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length,
        mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex j).val 0+k.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let bank := preparationSelectedRunBank k v base L.first copies keys L.selected
      let key := distillationReplayKey pattern (terminalDistillationLeaves (L.distillationBank keys)) first height
      f (tup [unary first,unary (4^height),unary i.val,tup bank,[pattern i]]) =
        [decide (key.1 i = 1),decide (key.2 i = 1)] := by
  obtain ⟨f,hf,h⟩ := nativeDistillationReplayKeyColumn_polytime
  refine ⟨f,hf,?_⟩
  intro k v base ambient sourceRounds plans L keys pattern first height i hFit hKeys hDigits copies bank key
  have hEnc : distillationKeyRecords (L.distillationBank keys) = tup bank := L.distillationBank_encode keys
  have hLeaves : first+4^height ≤ (L.distillationBank keys).length := by rwa [L.distillationBank_length]
  rw [← hEnc]
  exact h pattern (L.distillationBank keys) first height i hLeaves
    (L.distillationBank_enough keys hKeys) (L.distillationBank_digits keys hDigits)

end QSampVerif.PreparationLeafPlacement
