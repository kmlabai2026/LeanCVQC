import Theorems.Lem_QSampVerif_HonestAuthenticatedSchedule

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

private abbrev Omitted {m n : ℕ} (select : Fin m ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

/-- The actual three selected data addresses, followed by all spectator
addresses without changing their original labels. -/
noncomputable def selectedRegister {m n : ℕ} (select : Fin m ↪ Fin n) (A : Type*) :
    (Fin n → A) ≃ (Fin m → A) × (Omitted select → A) :=
  (Equiv.arrowCongr (selectedBankSplit select).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ A)

@[simp] theorem selectedRegister_apply_used {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*} (x : Fin n → A) :
    (selectedRegister select A x).1 = x ∘ select := rfl

@[simp] theorem selectedRegister_apply_unused {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*} (x : Fin n → A) :
    (selectedRegister select A x).2 = fun i => x i.1 := rfl

@[simp] theorem selectedRegister_symm_used {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*}
    (used : Fin m → A) (other : Omitted select → A) (i : Fin m) :
    (selectedRegister select A).symm (used,other) (select i) = used i := by
  exact congrFun (congrArg Prod.fst ((selectedRegister select A).apply_symm_apply (used,other))) i

@[simp] theorem selectedRegister_symm_unused {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*}
    (used : Fin m → A) (other : Omitted select → A) (i : Omitted select) :
    (selectedRegister select A).symm (used,other) i.1 = other i := by
  exact congrFun (congrArg Prod.snd ((selectedRegister select A).apply_symm_apply (used,other))) i

/-- Encode the untouched blocks into the quantum reference and leave the
designated logical input bits unencoded for a local gate identity. -/
noncomputable def focusSelectedRegister {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (b : Qubits m) (ar : (Omitted select → Report v) × Ref) : ℂ :=
  ∑ s : Omitted select → Bool, (∏ j : Omitted select, cipherBasis v π (k j.1) (s j) (ar.1 j)) *
    ψ ((selectedRegister select Bool).symm (b,s)) ar.2

theorem encodeRegister_select {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      encodeRegister v m π (k ∘ select) (focusSelectedRegister select π k ψ)
        (a ∘ select) ((fun j : Omitted select => a j.1),r) := by
  classical
  unfold encodeRegister focusSelectedRegister
  rw [← Equiv.sum_comp (selectedRegister select Bool).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.prod_comp (selectedBankSplit select), Fintype.prod_sum_type]
  simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, selectedRegister_symm_used,
    selectedRegister_symm_unused, mul_assoc]

private theorem focusSelectedRegister_ccz {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π k (logicalInstruction (.ccz (select 0) (select 1) (select 2)) ψ) =
      logicalInstruction (.ccz (0 : Fin 3) 1 2) (focusSelectedRegister select π k ψ) := by
  funext b ar
  unfold focusSelectedRegister logicalInstruction
  simp only [selectedRegister_symm_used]
  split <;> simp [Finset.sum_neg_distrib]

private theorem focusSelectedRegister_replaced {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (next : RegisterKeys v m)
    (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π
      ((selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1)) ψ =
      focusSelectedRegister select π k ψ := by
  funext b ar
  unfold focusSelectedRegister
  simp only [selectedRegister_symm_unused]

private noncomputable def reindexCipher {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n) :
    (RegisterBasis v n → Ref → ℂ) →ₗ[ℂ]
      (RegisterBasis v m → ((Omitted select → Report v) × Ref) → ℂ) where
  toFun f := fun b ar => f ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def unindexCipher {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n) :
    (RegisterBasis v m → ((Omitted select → Report v) × Ref) → ℂ) →ₗ[ℂ]
      (RegisterBasis v n → Ref → ℂ) where
  toFun f := fun x r => f (x ∘ select) ((fun j : Omitted select => x j.1),r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A literal authenticated CCZ witness on three data blocks operates on
arbitrary distinct selected data addresses of the complete register. All
physical spectator ciphertexts and keys are retained. -/
noncomputable def placeHonestCCZStep {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v))
    (localStep : HonestAuthenticatedStep v 3 ((Omitted select → Report v) × Ref) π (.ccz (0 : Fin 3) 1 2)) :
    HonestAuthenticatedStep v n Ref π (.ccz (select 0) (select 1) (select 2)) where
  physical k raw := (unindexCipher select).comp ((localStep.physical (k ∘ select) raw).comp (reindexCipher select))
  update k raw := (localStep.update (k ∘ select) raw).map (fun next =>
    (selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1))
  scale k raw := localStep.scale (k ∘ select) raw
  factor k raw ψ := by
    have hInput : reindexCipher select (encodeRegister v n π k ψ) =
        encodeRegister v 3 π (k ∘ select) (focusSelectedRegister select π k ψ) := by
      funext b ar
      change encodeRegister v n π k ψ ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2 = _
      rw [encodeRegister_select select]
      have hOne : (selectedRegister select (Report v)).symm (b,ar.1) ∘ select = b := by
        funext i
        exact selectedRegister_symm_used select b ar.1 i
      have hTwo : (fun i : Omitted select =>
          (selectedRegister select (Report v)).symm (b,ar.1) i.1) = ar.1 := by
        funext i
        exact selectedRegister_symm_unused select b ar.1 i
      rw [hOne, hTwo, Prod.eta]
    change unindexCipher select (localStep.physical (k ∘ select) raw
      (reindexCipher select (encodeRegister v n π k ψ))) = _
    rw [hInput, localStep.factor]
    cases he : localStep.update (k ∘ select) raw with
    | none => rfl
    | some next =>
      let key := (selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1)
      have hKey : key ∘ select = next := funext fun i => selectedRegister_symm_used select _ _ i
      funext a r
      change localStep.scale (k ∘ select) raw * encodeRegister v 3 π next
        (logicalInstruction (.ccz (0 : Fin 3) 1 2) (focusSelectedRegister select π k ψ))
        (a ∘ select) ((fun j : Omitted select => a j.1),r) =
        localStep.scale (k ∘ select) raw * encodeRegister v n π key
          (logicalInstruction (.ccz (select 0) (select 1) (select 2)) ψ) a r
      rw [encodeRegister_select select, hKey, focusSelectedRegister_replaced, focusSelectedRegister_ccz]
  rejectScale k raw h := by
    cases he : localStep.update (k ∘ select) raw with
    | none => exact localStep.rejectScale _ _ he
    | some p => simp [he] at h
  totalScale k := localStep.totalScale (k ∘ select)

end QSampVerif.TrapCode
