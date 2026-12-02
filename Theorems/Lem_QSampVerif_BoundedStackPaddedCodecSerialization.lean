import Theorems.Lem_QSampVerif_BoundedStackPaddedIO
import Theorems.Lem_QSampVerif_NativeRoutedSerialization

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms.Complexity Turing UnaryTupleArithmetic NativeRoutedSerialization

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

private abbrev count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private abbrev headCount := fieldHeader A.tm.Λ A.tm.σ

private def inputFamily : Family (fun c => 2 * c) (count A) 2 :=
  ⟨inputRoute A, inputTable A⟩

private theorem inputKind_bound (cap : ℕ) (o : Fin (count A cap)) :
    kindNumber A.tm.Γ A.tm.Λ A.tm.σ o < count A 1 := by
  rw [← fieldKind_eq_number cap o]
  apply Fin.isLt

private theorem inputTable_select (cap : ℕ) (o : Fin (count A cap)) :
    inputTable A cap o =
      inputTable A 1 ⟨kindNumber A.tm.Γ A.tm.Λ A.tm.σ o, inputKind_bound A cap o⟩ := by
  have hKind : (⟨kindNumber A.tm.Γ A.tm.Λ A.tm.σ o, inputKind_bound A cap o⟩ : Fin (count A 1)) =
      kindIndex (fieldKind ((fieldIndex cap).symm o)) := Fin.ext (fieldKind_eq_number cap o).symm
  rw [hKind]
  unfold inputTable kindIndex
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases (fieldIndex cap).symm o with l | (s | ⟨k, j, a⟩) <;> rfl

private theorem inputRoute_number (cap : ℕ) (o : Fin (count A cap)) (b : Fin 2) :
    (inputRoute A cap o b).map Fin.val =
      if o.val < headCount A then none else some (2 * positionNumber A.tm.Γ A.tm.Λ A.tm.σ o + b.val) := by
  rw [← fieldPosition_eq_number cap o]
  obtain ⟨k, rfl⟩ := (fieldIndex (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) cap).surjective o
  rw [Equiv.symm_apply_apply]
  rcases k with l | (s | ⟨k, j, a⟩)
  · rw [fieldIndex_label]
    have hl := (Fintype.equivFin A.tm.Λ l).isLt
    have h : (Fintype.equivFin A.tm.Λ l).val < headCount A := by unfold headCount fieldHeader; omega
    rw [if_pos h, inputRoute, Equiv.symm_apply_apply]
    rfl
  · rw [fieldIndex_state]
    have hs := (Fintype.equivFin A.tm.σ s).isLt
    have h : Fintype.card A.tm.Λ + (Fintype.equivFin A.tm.σ s).val < headCount A :=
      by unfold headCount fieldHeader; omega
    rw [if_pos h, inputRoute, Equiv.symm_apply_apply]
    rfl
  · rw [fieldIndex_cell]
    have h : ¬Fintype.card A.tm.Λ + (Fintype.card A.tm.σ +
        ((Fintype.equivFin (Σ k : A.tm.K, A.tm.Γ k) ⟨k, a⟩).val +
          Fintype.card (Σ k : A.tm.K, A.tm.Γ k) * j.val)) < headCount A := by unfold headCount fieldHeader; omega
    rw [if_neg h, inputRoute, Equiv.symm_apply_apply]
    rfl

/-- The padded input conversion has uniform native code for every capacity. -/
theorem inputCodec_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (inputCodec A cap)) := by
  let hSize : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hCount : HasProgram (fun a : Fin 2 → ℕ => count A (a 0)) := fieldCount_hasProgram (argument 0)
  let hCount₁ : HasProgram (fun a : Fin 1 → ℕ => count A (a 0)) := fieldCount_hasProgram (argument 0)
  let code (_ j : ℕ) := kindNumber A.tm.Γ A.tm.Λ A.tm.σ j
  let source (_ j : ℕ) :=
    if j / 2 < headCount A then 0 else 2 * positionNumber A.tm.Γ A.tm.Λ A.tm.σ (j / 2) + j % 2
  let enabled (_ j : ℕ) := if j / 2 < headCount A then 0 else 1
  have hSlot := argument (k := 2) 1
  have hi := UnaryFixedDivision.div hSlot 2
  have hj := UnaryFixedDivision.mod hSlot 2
  have hSrc : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)) :=
    ifLt hi (constant (headCount A)) (constant 0)
      (add (mul (constant 2) (positionNumber_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hi)) hj)
  have hEn : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)) :=
    ifLt hi (constant (headCount A)) (constant 0) (constant 1)
  have hs (cap : ℕ) (j : Fin (count A cap * 2)) :
      source cap j.val = (((inputFamily A).layout cap).gather.route j |>.map Fin.val).getD 0 := by
    let k : Fin (count A cap) × Fin 2 := finProdFinEquiv.symm j
    change source cap j.val = ((inputRoute A cap k.1 k.2).map Fin.val).getD 0
    rw [inputRoute_number]
    have h : k.1.val = j.val / 2 := rfl
    have h' : k.2.val = j.val % 2 := rfl
    rw [h, h']
    by_cases hj : j.val / 2 < headCount A <;> simp [source, hj]
  have he (cap : ℕ) (j : Fin (count A cap * 2)) :
      enabled cap j.val = if (((inputFamily A).layout cap).gather.route j).isSome then 1 else 0 := by
    let k : Fin (count A cap) × Fin 2 := finProdFinEquiv.symm j
    change enabled cap j.val = if (inputRoute A cap k.1 k.2).isSome then 1 else 0
    have hm : (inputRoute A cap k.1 k.2).isSome = ((inputRoute A cap k.1 k.2).map Fin.val).isSome :=
      Option.isSome_map.symm
    rw [hm, inputRoute_number]
    have h : k.1.val = j.val / 2 := rfl
    have h' : k.2.val = j.val % 2 := rfl
    rw [h, h']
    by_cases hj : j.val / 2 < headCount A <;> simp [enabled, hj]
  exact (inputFamily A).circuit_polytime hSize hCount hCount₁ (inputTable A 1) code
    (kindNumber_hasProgram hSlot) (inputKind_bound A) (inputTable_select A) source enabled hSrc hEn hs he

private def outputFamily : Family (count A) (fun c => 2 * c) 2 :=
  ⟨outputRoute A, outputTable⟩

private def outputSymbol (b : Bool) : ℕ :=
  (kindIndex (.inr (.inr ⟨A.tm.k₁, A.outputAlphabet.symm b⟩)) :
    Fin (count A 1)).val

private theorem outputRoute_number (cap : ℕ) (o : Fin (2 * cap)) (b : Fin 2) :
    (outputRoute A cap o b).map Fin.val =
      some ((if b.val < 1 then outputSymbol A false else outputSymbol A true) +
        cellStride A.tm.Γ * (o.val / 2)) := by
  have hBool : (decide (b = 1)) = if b.val < 1 then false else true := by
    fin_cases b <;> rfl
  let letter := A.outputAlphabet.symm (decide (b = 1))
  have hn : outputSymbol A (decide (b = 1)) =
      Fintype.card A.tm.Λ + (Fintype.card A.tm.σ +
        (Fintype.equivFin (Σ k : A.tm.K, A.tm.Γ k) ⟨A.tm.k₁, letter⟩).val) := by
    change (fieldIndex 1 (.inr (.inr ⟨A.tm.k₁, 0, letter⟩))).val = _
    rw [fieldIndex_cell]
    simp
  have hn' : outputSymbol A (decide (b = 1)) =
      if b.val < 1 then outputSymbol A false else outputSymbol A true := by
    rw [hBool]
    split <;> rfl
  rw [← hn', hn]
  unfold outputRoute
  simp only [Option.map_some, fieldIndex_cell, Nat.add_assoc]
  rfl

/-- The padded output conversion has uniform native code for every capacity. -/
theorem outputCodec_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (outputCodec A cap)) := by
  let hSize : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hSize₁ : HasProgram (fun a : Fin 1 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hCount : HasProgram (fun a : Fin 2 → ℕ => count A (a 0)) := fieldCount_hasProgram (argument 0)
  let code (_ j : ℕ) := j % 2
  let source (_ j : ℕ) :=
    (if j % 2 < 1 then outputSymbol A false else outputSymbol A true) + cellStride A.tm.Γ * ((j / 2) / 2)
  have hSlot := argument (k := 2) 1
  have hi := UnaryFixedDivision.div hSlot 2
  have hj := UnaryFixedDivision.mod hSlot 2
  have hSrc : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)) :=
    add (ifLt hj (constant 1) (constant (outputSymbol A false)) (constant (outputSymbol A true)))
      (mul (constant (cellStride A.tm.Γ)) (UnaryFixedDivision.div hi 2))
  have hCode (cap : ℕ) (j : Fin (2 * cap)) : code cap j.val < 2 := Nat.mod_lt _ (by decide)
  have hTable (cap : ℕ) (j : Fin (2 * cap)) :
      outputTable cap j = outputTable 1 ⟨code cap j.val, hCode cap j⟩ := by
    unfold outputTable
    dsimp only [code]
    rw [Nat.mod_mod]
  have hs (cap : ℕ) (j : Fin ((2 * cap) * 2)) :
      source cap j.val = (((outputFamily A).layout cap).gather.route j |>.map Fin.val).getD 0 := by
    let k : Fin (2 * cap) × Fin 2 := finProdFinEquiv.symm j
    change source cap j.val = ((outputRoute A cap k.1 k.2).map Fin.val).getD 0
    rw [outputRoute_number]
    rfl
  exact (outputFamily A).circuit_polytime hCount hSize hSize₁ (outputTable 1) code hj hCode hTable
    source (fun _ _ => 1) hSrc (constant 1) hs (fun _ _ => rfl)

end

end QSampVerif.BoundedStackExecution.Padded
