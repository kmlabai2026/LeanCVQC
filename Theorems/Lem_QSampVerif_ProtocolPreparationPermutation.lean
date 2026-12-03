import Theorems.Lem_QSampVerif_ProtocolPreparationReset
import Theorems.Lem_QSampVerif_BrickworkPermutationExecution

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity

noncomputable section

theorem blockWithControl_last (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    k.blockWithControl v j (Fin.last (3*7^v)) = Fin.last (k.resourceRows v) := by
  have h : ¬(Fin.last (3*7^v)).val < 3*7^v := by
    simp only [Fin.val_last,lt_self_iff_false,not_false_eq_true]
  change (if h : (Fin.last (3*7^v)).val < 3*7^v then k.physicalBlock v j ⟨_,h⟩ else _) = _
  rw [dif_neg h]
  rfl

private theorem filterMap_optionMap {α β : Type*} (f : α → β) (xs : List (Option α)) :
    (xs.map (Option.map f)).filterMap id = (xs.filterMap id).map f := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | none => exact ih
    | some a => exact congrArg (f a :: ·) ih

/-- Each block runs the original private network using the same restored
control. The formula evaluates the actual chronological word. -/
theorem run_privatePermutation (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (ψ : QState (k.physicalWires v))
    (hPlus : ∀ x bit, ψ (Function.update x (Fin.last (k.resourceRows v)) bit) = ψ x) (x : Qubits (k.physicalWires v)) :
    runLayer ((k.privatePermutation v π).filterMap id) ψ x =
      ψ ((List.finRange k.logicalWires).foldr (fun j y => permutedBankBasis (k.blockWithControl v j) π y) x) := by
  let orig := fixedSecretPermutationSlots π
  let block (j : Fin k.logicalWires) := k.blockWithControl v j
  let word (j : Fin k.logicalWires) := (orig.filterMap id).map (Steane.embedInstr (block j))
  let permute (j : Fin k.logicalWires) (y : Qubits (k.physicalWires v)) := permutedBankBasis (block j) π y
  have hWord : (k.privatePermutation v π).filterMap id = (List.finRange k.logicalWires).flatMap word := by
    unfold privatePermutation
    rw [List.ofFn_eq_map,← List.flatMap_def,List.filterMap_flatMap]
    apply List.flatMap_congr
    intro j _
    exact filterMap_optionMap (Steane.embedInstr (block j)) orig
  have hRun (js : List (Fin k.logicalWires)) (φ : QState (k.physicalWires v))
      (hΦ : ∀ y bit, φ (Function.update y (Fin.last (k.resourceRows v)) bit) = φ y) (y : Qubits (k.physicalWires v)) :
      runLayer (js.flatMap word) φ y = φ (js.foldr permute y) := by
    induction js generalizing φ y with
    | nil => rfl
    | cons j js ih =>
      have hControl : block j (Fin.last (3*7^v)) = Fin.last (k.resourceRows v) := k.blockWithControl_last v j
      have hSwitch := runEmbeddedFixedSecretPermutationSlots (block j) π φ (fun z bit => by rw [hControl]; exact hΦ z bit)
      have hNext (z : Qubits (k.physicalWires v)) (bit : Bool) :
          runLayer (word j) φ (Function.update z (Fin.last (k.resourceRows v)) bit) = runLayer (word j) φ z := by
        rw [← hControl]
        exact hSwitch.2 z bit
      simp only [List.flatMap_cons,List.foldr_cons]
      rw [show runLayer (word j ++ js.flatMap word) φ = runLayer (js.flatMap word) (runLayer (word j) φ) from List.foldl_append ..,
        ih _ hNext]
      exact hSwitch.1 _
  rw [hWord]
  exact hRun _ ψ hPlus x

end

end QSampVerif.PreparationTreeKind
