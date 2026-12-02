import Theorems.Lem_QSampVerif_AuthenticatedCCZPlacement

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

private theorem encodeRegister_two {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 2) (ψ : Qubits 2 → Ref → ℂ) (a : RegisterBasis v 2) (r : Ref) :
    encodeRegister v 2 π k ψ a r =
      encryptPair π (k 0) (k 1) (attachTrapsPair (steanePairAmplitude v
        (fun b t => ψ ![b.1,b.2] t))) (a 0) (a 1) r := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type, encryptPair_attachTrapsPair]
  change (∑ b : Bool, ∑ c : Bool,
      (∏ i : Fin 2, cipherBasis v π (k i) (![b,c] i) (a i)) * ψ ![b,c] r) =
      encrypt π (k 0) (encodeWithTraps v (fun b (_ : Unit) => encrypt π (k 1)
        (encodeWithTraps v (fun c (_ : Unit) => ψ ![b,c] r)) (a 1) ())) (a 0) ()
  rw [← cipherBasis_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← cipherBasis_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

/-- The selected target line is changed by the selected control line. -/
def logicalCNOTAt {Ref : Type*} {n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  ψ (Function.update x (select 1) (xor (x (select 0)) (x (select 1)))) r

private def logicalCNOT₂ {Ref : Type*} (ψ : Qubits 2 → Ref → ℂ) (x : Qubits 2) (r : Ref) : ℂ :=
  ψ ![x 0,xor (x 0) (x 1)] r

private theorem focusSelectedRegister_cnot {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π k (logicalCNOTAt select ψ) =
      logicalCNOT₂ (focusSelectedRegister select π k ψ) := by
  let e := selectedRegister select Bool
  have hNe : select (0 : Fin 2) ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  have h (b : Qubits 2) (s : {j : Fin n // j ∉ Set.range select} → Bool) :
      Function.update (e.symm (b,s)) (select 1) (xor (b 0) (b 1)) =
        e.symm (![b 0,xor (b 0) (b 1)],s) := by
    apply e.injective
    apply Prod.ext
    · funext i
      simp only [e, selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
      fin_cases i
      · change Function.update ((selectedRegister select Bool).symm (b,s)) (select 1)
          (xor (b 0) (b 1)) (select 0) = b 0
        rw [Function.update_of_ne hNe, selectedRegister_symm_used]
      · change Function.update ((selectedRegister select Bool).symm (b,s)) (select 1)
          (xor (b 0) (b 1)) (select 1) = xor (b 0) (b 1)
        rw [Function.update_self]
    · funext i
      simp only [e, selectedRegister_apply_unused, Equiv.apply_symm_apply]
      have hi : i.1 ≠ select 1 := fun hh => i.2 ⟨1,hh.symm⟩
      rw [Function.update_of_ne hi, selectedRegister_symm_unused]
  funext b ar
  simp only [focusSelectedRegister, logicalCNOTAt, logicalCNOT₂, selectedRegister_symm_used]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (fun z => (∏ j, cipherBasis v π (k j.1) (s j) (ar.1 j)) * ψ z ar.2) (h b s)

/-- Transversal CNOT on two selected ciphertext blocks, retaining every
spectator bit and working directly on the existing arbitrary physical state. -/
def physicalCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  ψ (Function.update a (select 1) (a (select 1) + a (select 0))) r

/-- The exact two updated Pauli masks in the original full register order. -/
noncomputable def registerCNOTKeys {v n : ℕ} (select : Fin 2 ↪ Fin n) (k : RegisterKeys v n) : RegisterKeys v n :=
  let p := cnotPadUpdate (k (select 0)) (k (select 1))
  (selectedRegister select (Pad (Positions v))).symm (![p.1,p.2],fun j => k j.1)

/-- The literal aligned CNOT implements its logical operation for a joint
authenticated input, with the known two-mask update and arbitrary spectators. -/
theorem physicalCNOTAt_factor {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (encodeRegister v n π k ψ) a r =
      encodeRegister v n π (registerCNOTKeys select k) (logicalCNOTAt select ψ) a r := by
  unfold physicalCNOTAt
  let b := Function.update a (select 1) (a (select 1) + a (select 0))
  let key := registerCNOTKeys select k
  change encodeRegister v n π k ψ b r = encodeRegister v n π key (logicalCNOTAt select ψ) a r
  rw [encodeRegister_select select π k ψ b r, encodeRegister_select select π key]
  have hOff (j : {j : Fin n // j ∉ Set.range select}) : b j.1 = a j.1 :=
    Function.update_of_ne (fun h => j.2 ⟨1,h.symm⟩) _ _
  have hOffK (j : {j : Fin n // j ∉ Set.range select}) : key j.1 = k j.1 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_unused]
  have hFocus : focusSelectedRegister select π key (logicalCNOTAt select ψ) =
      logicalCNOT₂ (focusSelectedRegister select π k ψ) := by
    rw [focusSelectedRegister_cnot]
    funext x ar
    unfold logicalCNOT₂ focusSelectedRegister
    simp only [hOffK]
  rw [hFocus]
  simp only [hOff]
  rw [encodeRegister_two, encodeRegister_two]
  have hb0 : b (select 0) = a (select 0) :=
    Function.update_of_ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (select.injective he)) _ _
  have hb1 : b (select 1) = a (select 1) + a (select 0) := Function.update_self ..
  have hKey0 : key (select 0) = (cnotPadUpdate (k (select 0)) (k (select 1))).1 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_used]
    rfl
  have hKey1 : key (select 1) = (cnotPadUpdate (k (select 0)) (k (select 1))).2 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_used]
    rfl
  simp only [Function.comp_apply, hb0, hb1, hKey0, hKey1, logicalCNOT₂,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact homomorphicCNOT_encoded v π (k (select 0)) (k (select 1))
    (fun x t => focusSelectedRegister select π k ψ ![x.1,x.2] t) (a (select 0)) (a (select 1)) _

end QSampVerif.TrapCode
