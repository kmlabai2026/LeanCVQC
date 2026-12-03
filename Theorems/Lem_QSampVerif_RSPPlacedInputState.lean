import Theorems.Lem_QSampVerif_RSPReferenceEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

/-- Put a compact input on the given physical wires with zero
spectator coordinates. -/
def placeZeroSpectators {m n : ℕ} (e : Fin m ↪ Fin n) (ψ : QState m) : QState n :=
  fun x =>
    let split := wireSubsetBasisEquiv e x
    if split.2 = (fun _ => false) then ψ split.1 else 0

theorem referenceMarginal_placeZeroSpectators {m n : ℕ} (e : Fin m ↪ Fin n) (ψ : QState m) :
    let φ := placeZeroSpectators e ψ
    referenceMarginal e (Matrix.vecMulVec φ (star φ)) = Matrix.vecMulVec ψ (star ψ) := by
  intro φ
  let split := wireSubsetBasisEquiv e
  let zero : {j : Fin n // j ∉ Set.range e} → Bool := fun _ => false
  have hAt (u : Qubits m) (s : {j : Fin n // j ∉ Set.range e} → Bool) :
      φ (split.symm (u,s)) = if s = zero then ψ u else 0 := by
    change (if (split (split.symm (u,s))).2 = zero then ψ (split (split.symm (u,s))).1 else 0) = _
    rw [split.apply_symm_apply]
  ext x y
  change (∑ s, φ (split.symm (x,s)) * star (φ (split.symm (y,s)))) = ψ x * star (ψ y)
  simp_rw [hAt]
  rw [Finset.sum_eq_single zero]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

theorem bornWeight_placeZeroSpectators {m n : ℕ} (e : Fin m ↪ Fin n) (ψ : QState m) :
    bornWeight (placeZeroSpectators e ψ) = bornWeight ψ := by
  let split := wireSubsetBasisEquiv e
  let zero : {j : Fin n // j ∉ Set.range e} → Bool := fun _ => false
  let φ := placeZeroSpectators e ψ
  let mass (x : Qubits n) := ‖φ x‖ ^ 2
  change (∑ x, mass x) = ∑ u, ‖ψ u‖ ^ 2
  rw [← split.symm.sum_comp mass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  have hAt (s : {j : Fin n // j ∉ Set.range e} → Bool) :
      mass (split.symm (u,s)) = if s = zero then ‖ψ u‖ ^ 2 else 0 := by
    change ‖(if (split (split.symm (u,s))).2 = zero then ψ (split (split.symm (u,s))).1 else 0)‖ ^ 2 = _
    rw [split.apply_symm_apply]
    by_cases h : s = zero <;> simp [h]
  simp_rw [hAt]
  rw [Finset.sum_eq_single zero]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

end

end QSampVerif.HNTest.NativeMeasurement
