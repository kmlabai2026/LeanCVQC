import Theorems.Lem_QSampVerif_RealCopyBrickworkVertical
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def onlyRow {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) : Fin rows → Matrix Bool Bool ℂ :=
  Function.update (fun _ => 1) r M

private theorem onlyRow_entry {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) (x y : Qubits rows) :
    rowTensor (onlyRow r M) x y = if ∀ i, i ≠ r → y i = x i then M (x r) (y r) else 0 := by
  rw [rowTensor, Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  simp only [onlyRow, Function.update_self]
  by_cases h : ∀ i, i ≠ r → y i = x i
  · have hOne : ∏ i ∈ (Finset.univ : Finset (Fin rows)).erase r,
      Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) r M i (x i) (y i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne, h i hne, Matrix.one_apply_eq]
    rw [hOne, one_mul, if_pos h]
  · push Not at h
    obtain ⟨i,hi,he⟩ := h
    have hZero : ∏ i ∈ (Finset.univ : Finset (Fin rows)).erase r,
        Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) r M i (x i) (y i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
      rw [Function.update_of_ne hi, Matrix.one_apply_ne he.symm]
    rw [hZero, zero_mul, if_neg (fun h => he (h i hi))]

/-- A matrix on one native coordinate is the corresponding row tensor
with identity matrices on all the other coordinates. -/
theorem apply1_rowTensor {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) (u : QState rows) :
    apply1 M r u = rowTensor (onlyRow r M) *ᵥ u := by
  funext x
  let e : Bool ↪ Qubits rows := ⟨Function.update x r, fun a b h => by simpa only [Function.update_self] using congrFun h r⟩
  let good (y : Qubits rows) := ∀ i, i ≠ r → y i = x i
  have hCover : (Finset.univ : Finset Bool).map e = Finset.univ.filter good := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,rfl⟩ i hi
      exact Function.update_of_ne hi a x
    · intro h
      refine ⟨y r,funext fun i => ?_⟩
      by_cases hi : i = r
      · subst i
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne hi _ _).trans (h i hi).symm
  let f (y : Qubits rows) := M (x r) (y r) * u y
  calc
    _ = ∑ y ∈ (Finset.univ : Finset Bool).map e, f y := by
      rw [Finset.sum_map]
      change (∑ a : Bool, M (x r) a * u (Function.update x r a)) =
        ∑ a : Bool, M (x r) ((Function.update x r a) r) * u (Function.update x r a)
      simp only [Function.update_self]
    _ = _ := by
      rw [hCover, Finset.sum_filter, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro y _
      rw [onlyRow_entry]
      by_cases h : good y <;> simp [good, f, h]

/-- Applying the designated local matrices once each, in the stated row
order, gives the tensor of those matrices on all processed rows. -/
theorem rowSweep_eq_rowTensor {rows : ℕ} (M : Fin rows → Matrix Bool Bool ℂ)
    (rs : List (Fin rows)) (hRows : rs.Nodup) (u : QState rows) :
    rs.foldl (fun φ r => apply1 (M r) r φ) u =
      rowTensor (fun i => if i ∈ rs then M i else 1) *ᵥ u := by
  induction rs using List.reverseRecOn with
  | nil => simp [rowTensor_one]
  | append_singleton xs r ih =>
    have hs := List.nodup_append.mp hRows
    have hr : r ∉ xs := fun h => hs.2.2 r h r List.mem_cons_self rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hs.1, apply1_rowTensor, Matrix.mulVec_mulVec, rowTensor_mul]
    congr 2
    funext j
    by_cases he : j = r
    · subst j
      simp [onlyRow, hr]
    · simp [onlyRow, he]

theorem allRows_eq_rowTensor {rows : ℕ} (M : Fin rows → Matrix Bool Bool ℂ) (u : QState rows) :
    (List.finRange rows).foldl (fun φ r => apply1 (M r) r φ) u = rowTensor M *ᵥ u := by
  rw [rowSweep_eq_rowTensor M _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]

/-- The terminal command leaves the original X bit and the computed
Pauli Z bit in the actual ordered output rows. -/
def terminalPauli {rows : ℕ} (keys : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  rowTensor fun i => pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val

def terminalPhase {rows : ℕ} (keys : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  rowTensor fun i => gateT ^ (downgradeCommand (keys i).1 (keys i).2).val

theorem terminalPhase_transport {rows : ℕ} (keys : Fin rows → RealCopyWireKey) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ terminalPhase keys * realCopyRowPad keys = a • terminalPauli keys := by
  choose c hC hKey using fun i => padDowngrade (keys i).1 (keys i).2
  refine ⟨∏ i, c i, by simp only [Complex.norm_prod,hC,Finset.prod_const_one],?_⟩
  simp only [terminalPhase, realCopyRowPad, realCopyWirePad, terminalPauli, rowTensor_mul, hKey, rowTensor_smul]

end

end QSampVerif
