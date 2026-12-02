import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput
import Theorems.Lem_QSampVerif_AuthenticatedCCZPlacement

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Classical

abbrev OutsideSelection {m n : ℕ} (select : Fin m ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range select}

/-- Ciphertext tensor encoding on the exact complement of a selected address
embedding, retaining the original pad of each omitted block. -/
noncomputable def encodeOutsideSelection {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (φ : (OutsideSelection select → Bool) → ℂ)
    (a : OutsideSelection select → Report v) : ℂ :=
  ∑ b : OutsideSelection select → Bool,
    (∏ j, cipherBasis v π (k j.1) (b j) (a j)) * φ b

/-- A product between selected data and its independent discarded register
stays a product beneath the trap encoding, in the actual native coordinates. -/
theorem encodeRegister_selected_product {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits m → Ref → ℂ) (φ : (OutsideSelection select → Bool) → ℂ)
    (a : RegisterBasis v m) (o : OutsideSelection select → Report v) (r : Ref) :
    encodeRegister v n π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2))
      ((selectedRegister select (Report v)).symm (a,o)) r =
      encodeRegister v m π (k ∘ select) ψ a r * encodeOutsideSelection select π k φ o := by
  rw [encodeRegister_select select]
  simp only [← selectedRegister_apply_used select, ← selectedRegister_apply_unused select, Equiv.apply_symm_apply]
  have h : focusSelectedRegister select π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2)) =
      fun b ar => ψ b ar.2 * encodeOutsideSelection select π k φ ar.1 := by
    funext b ar
    unfold focusSelectedRegister encodeOutsideSelection
    simp only [Equiv.apply_symm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h]
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem encodeOutsideSelection_weight {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (φ : (OutsideSelection select → Bool) → ℂ) :
    (∑ a, ‖encodeOutsideSelection select π k φ a‖ ^ 2) = ∑ b, ‖φ b‖ ^ 2 := by
  let R := OutsideSelection select
  let d := Fintype.card R
  let e : R ≃ Fin d := Fintype.equivFin R
  let changeBasis (A : Type) := Equiv.arrowCongr e (Equiv.refl A)
  let k' j := k (e.symm j).1
  let φ' (b : Qubits d) (_ : Unit) := φ ((changeBasis Bool).symm b)
  have h (a : R → Report v) :
      encodeOutsideSelection select π k φ a = encodeRegister v d π k' φ' (changeBasis (Report v) a) () := by
    unfold encodeOutsideSelection encodeRegister
    rw [← Equiv.sum_comp (changeBasis Bool).symm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Equiv.prod_comp e.symm]
    have hB (j : Fin d) : (changeBasis Bool).symm b (e.symm j) = b j := by
      change b (e (e.symm j)) = _
      rw [e.apply_symm_apply]
    simp only [hB]
    rfl
  have hN := Equiv.sum_comp (changeBasis (Report v))
    (fun a => ‖encodeRegister v d π k' φ' a ()‖ ^ 2)
  calc
    _ = ∑ a : R → Report v, ‖encodeRegister v d π k' φ' (changeBasis (Report v) a) ()‖ ^ 2 :=
      Finset.sum_congr rfl (fun a _ => by rw [h a])
    _ = _ := hN.trans ((encodeRegister_total_weight v d π k' φ' ()).trans
      (Equiv.sum_comp (changeBasis Bool).symm (fun b => ‖φ b‖ ^ 2)))

/-- The physical trace of a normalized independent complement preserves
every selected ciphertext ket-bra entry and all reference coordinates. -/
theorem traceOutsideSelection {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits m → Ref → ℂ) (φ : (OutsideSelection select → Bool) → ℂ)
    (hφ : (∑ b, ‖φ b‖ ^ 2) = 1) (a a' : RegisterBasis v m) (r s : Ref) :
    let γ := encodeRegister v n π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2))
    let e := (selectedRegister select (Report v)).symm
    (∑ o, γ (e (a,o)) r * star (γ (e (a',o)) s)) =
      encodeRegister v m π (k ∘ select) ψ a r * star (encodeRegister v m π (k ∘ select) ψ a' s) := by
  dsimp only
  simp only [encodeRegister_selected_product]
  let F := encodeOutsideSelection select π k φ
  let C := encodeRegister v m π (k ∘ select) ψ a r * star (encodeRegister v m π (k ∘ select) ψ a' s)
  have h (d : OutsideSelection select → Report v) : F d * star (F d) = ((‖F d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  have hu : (∑ d, F d * star (F d)) = 1 := by
    simp only [h, ← Complex.ofReal_sum]
    exact congrArg (fun x : ℝ => (x : ℂ)) ((encodeOutsideSelection_weight select π k φ).trans hφ)
  calc
    _ = ∑ d, C * (F d * star (F d)) := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [C,F,star_mul]
      ring
    _ = C := by rw [← Finset.mul_sum, hu, mul_one]

end QSampVerif.TrapCode
