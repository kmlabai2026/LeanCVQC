import Theorems.Lem_QSampVerif_ProtocolPreparationEncoding
import Theorems.Lem_QSampVerif_ProtocolPreparationPermutation
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Classical

noncomputable section

/-- The original wire order consists of the data, zero traps and plus
traps of each logical block, followed by one common swap control. -/
def bankChart (k : PreparationTreeKind) (v : ℕ) :
    (Fin k.logicalWires × Positions v) ⊕ Fin 1 ≃ Fin (k.physicalWires v) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv) (Equiv.refl _)).trans finSumFinEquiv

theorem bankChart_inl (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) :
    k.bankChart v (.inl (j,p)) = k.physicalBlock v j (finProdFinEquiv p) := rfl

theorem bankChart_control (k : PreparationTreeKind) (v : ℕ) (i : Fin 1) :
    k.bankChart v (.inr i) = Fin.last (k.resourceRows v) := by
  have h : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem bankChart_data (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (7^v)) :
    k.bankChart v (.inl (j,(0,i))) = k.dataWire v j i := by
  rw [bankChart_inl]
  apply congrArg (k.physicalBlock v j)
  apply Fin.ext
  change i.val + (7^v)*0 = i.val
  simp

theorem bankChart_mem_dataSupport (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (a : Fin 3) (i : Fin (7^v)) : k.bankChart v (.inl (j,(a,i))) ∈ k.dataSupport v ↔ a = 0 := by
  constructor
  · rintro ⟨l,t,h⟩
    rw [← bankChart_data] at h
    have hLabels := (Sum.inl.inj (k.bankChart v |>.injective h))
    exact (congrArg (fun x : Fin k.logicalWires × Positions v => x.2.1) hLabels).symm
  · rintro rfl
    exact ⟨j,i,(k.bankChart_data v j i).symm⟩

theorem bankChart_control_off_dataSupport (k : PreparationTreeKind) (v : ℕ) (i : Fin 1) :
    k.bankChart v (.inr i) ∉ k.dataSupport v := by
  rintro ⟨j,t,h⟩
  rw [← bankChart_data] at h
  exact Sum.inl_ne_inr ((k.bankChart v).injective h)

private theorem resetWires_block_iff (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Fin (3*7^v)) :
    k.physicalBlock v j p ∈ k.resetWires v ↔ p.val < 2*7^v := by
  constructor
  · intro h
    obtain ⟨block,hBlock,hWithin⟩ := List.mem_flatten.mp h
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hBlock
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hWithin
    have hSame := (physicalBlock_eq hi).2
    rw [← hSame]
    exact i.isLt
  · intro h
    let i : Fin (2*7^v) := ⟨p.val,h⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

theorem bankChart_mem_resetWires (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (a : Fin 3) (i : Fin (7^v)) : k.bankChart v (.inl (j,(a,i))) ∈ k.resetWires v ↔ a ≠ 2 := by
  rw [bankChart_inl,resetWires_block_iff]
  change i.val + (7^v)*a.val < 2*7^v ↔ a ≠ 2
  have hi := i.isLt
  fin_cases a <;> simp <;> omega

theorem blockWithControl_castSucc (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (3*7^v)) :
    k.blockWithControl v j i.castSucc = k.physicalBlock v j i := by
  have h : i.castSucc.val < 3*7^v := i.isLt
  change (if h : i.castSucc.val < 3*7^v then k.physicalBlock v j ⟨_,h⟩ else _) = _
  rw [dif_pos h]
  rfl

theorem permutedBankBasis_block (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j l : Fin k.logicalWires) (i : Fin (3*7^v)) :
    permutedBankBasis (k.blockWithControl v j) π x (k.physicalBlock v l i) =
      x (k.physicalBlock v l (if j = l then π i else i)) := by
  by_cases h : j = l
  · subst l
    rw [if_pos rfl,← k.blockWithControl_castSucc v j i,permutedBankBasis,Steane.replaceBits_inside,Fin.lastCases_castSucc,
      k.blockWithControl_castSucc]
  · rw [if_neg h,permutedBankBasis,Steane.replaceBits_outside]
    rintro ⟨t,ht⟩
    induction t using Fin.lastCases with
    | last =>
      rw [k.blockWithControl_last] at ht
      have hLt := (finProdFinEquiv (l,i) : Fin (k.resourceRows v)).isLt
      have hVal := congrArg (fun b : Fin (k.physicalWires v) => b.val) ht
      exact (Nat.ne_of_lt hLt) hVal.symm
    | cast a =>
      rw [k.blockWithControl_castSucc] at ht
      exact h (physicalBlock_eq ht).1

theorem permutedBankBasis_control (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (j : Fin k.logicalWires) :
    permutedBankBasis (k.blockWithControl v j) π x (Fin.last (k.resourceRows v)) = x (Fin.last (k.resourceRows v)) := by
  rw [← k.blockWithControl_last v j,permutedBankBasis,Steane.replaceBits_inside,Fin.lastCases_last]

def preparationPullback (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (x : Qubits (k.physicalWires v)) :
    Qubits (k.physicalWires v) :=
  (List.finRange k.logicalWires).foldr (fun j y => permutedBankBasis (k.blockWithControl v j) π y) x

theorem preparationPullback_block (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) (l : Fin k.logicalWires) (i : Fin (3*7^v)) :
    k.preparationPullback v π x (k.physicalBlock v l i) = x (k.physicalBlock v l (π i)) := by
  have hFold (js : List (Fin k.logicalWires)) (hDistinct : js.Nodup) (i : Fin (3*7^v)) :
      js.foldr (fun j y => permutedBankBasis (k.blockWithControl v j) π y) x (k.physicalBlock v l i) =
        x (k.physicalBlock v l (if l ∈ js then π i else i)) := by
    induction js generalizing i with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldr_cons,k.permutedBankBasis_block,ih (List.nodup_cons.mp hDistinct).2]
      by_cases h : j = l
      · subst j
        simp [(List.nodup_cons.mp hDistinct).1]
      · simp [h,Ne.symm h]
  simpa [preparationPullback] using hFold (List.finRange k.logicalWires) (List.nodup_finRange _) i

theorem preparationPullback_control (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Qubits (k.physicalWires v)) :
    k.preparationPullback v π x (Fin.last (k.resourceRows v)) = x (Fin.last (k.resourceRows v)) := by
  unfold preparationPullback
  induction List.finRange k.logicalWires with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons,k.permutedBankBasis_control,ih]

end

end QSampVerif.PreparationTreeKind
