import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

private abbrev Spectator {n m : ℕ} (e : Fin n ↪ Fin m) := {i : Fin m // i ∉ Set.range e} → Bool

/-- The local effect acts as identity on the spectator basis in the
original physical coordinate order. -/
def liftReferenceEffect {n m : ℕ} (e : Fin n ↪ Fin m) (F : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits m) (Qubits m) ℂ :=
  let chart := wireSubsetBasisEquiv e
  (F ⊗ₖ (1 : Matrix (Spectator e) (Spectator e) ℂ)).submatrix chart chart

private theorem liftReferenceEffect_complement {n m : ℕ} (e : Fin n ↪ Fin m) (F : Matrix (Qubits n) (Qubits n) ℂ) :
    letI : DecidableEq (Qubits n) := Classical.decEq _
    letI : DecidableEq (Qubits m) := Classical.decEq _
    liftReferenceEffect e (1-F) = 1-liftReferenceEffect e F := by
  let chart := wireSubsetBasisEquiv e
  ext x y
  simp only [liftReferenceEffect,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.one_apply]
  by_cases h₁ : (chart x).1 = (chart y).1 <;> by_cases h₂ : (chart x).2 = (chart y).2
  · have h : x = y := chart.injective (Prod.ext h₁ h₂)
    simp only [h,if_true,mul_one]
  · have h : x ≠ y := fun he => h₂ (congrArg (fun z => (chart z).2) he)
    simp only [chart] at h₁ h₂
    simp only [h,h₁,h₂,if_true,if_false,mul_zero,sub_zero]
  · have h : x ≠ y := fun he => h₁ (congrArg (fun z => (chart z).1) he)
    simp only [chart] at h₁ h₂
    simp only [h,h₁,h₂,if_true,if_false,mul_one]
  · have h : x ≠ y := fun he => h₁ (congrArg (fun z => (chart z).1) he)
    simp only [chart] at h₁ h₂
    simp only [h,h₁,h₂,if_false,mul_zero,sub_zero]

theorem liftReferenceEffect_bounded {n m : ℕ} (e : Fin n ↪ Fin m) (F : Matrix (Qubits n) (Qubits n) ℂ)
    (h : IndependentEnsembleHybrid.IsEffect F) : IndependentEnsembleHybrid.IsEffect (liftReferenceEffect e F) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let _ : DecidableEq (Qubits m) := Classical.decEq _
  have hOne : (1 : Matrix (Spectator e) (Spectator e) ℂ).PosSemidef := Matrix.PosSemidef.one
  refine ⟨(h.1.kronecker hOne).submatrix _,?_⟩
  rw [← liftReferenceEffect_complement e F]
  exact (h.2.kronecker hOne).submatrix _

/-- Pair the lifted operator with an arbitrary entangled state by tracing
the local effect against its ordered reduced input. -/
theorem quad_liftReferenceEffect {n m : ℕ} (e : Fin n ↪ Fin m) (F : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState m) :
    quad (liftReferenceEffect e F) ψ = (F * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace := by
  let chart := wireSubsetBasisEquiv e
  let fiber (s : Spectator e) (u : Qubits n) := ψ (chart.symm (u,s))
  have hMul (u : Qubits n) (s : Spectator e) :
      ((liftReferenceEffect e F) *ᵥ ψ) (chart.symm (u,s)) = (F *ᵥ fiber s) u := by
    let term (x : Qubits m) := liftReferenceEffect e F (chart.symm (u,s)) x * ψ x
    change (∑ x, term x) = _
    rw [← chart.symm.sum_comp term,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    have hEntry (t : Spectator e) : term (chart.symm (v,t)) = if s = t then F u v * fiber t v else 0 := by
      change ((F ⊗ₖ (1 : Matrix (Spectator e) (Spectator e) ℂ)) (chart (chart.symm (u,s)))
        (chart (chart.symm (v,t)))) * fiber t v = _
      rw [chart.apply_symm_apply,chart.apply_symm_apply]
      by_cases h : s = t <;> simp [Matrix.kroneckerMap_apply,h]
    simp_rw [hEntry]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      exact if_neg (Ne.symm ht)
    · simp
  calc
    _ = ∑ s : Spectator e, quad F (fiber s) := by
      let term (x : Qubits m) := star (ψ x) * ((liftReferenceEffect e F) *ᵥ ψ) x
      change (∑ x, term x) = _
      rw [← chart.symm.sum_comp term,Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp only [term,hMul,quad,dotProduct,Pi.star_apply,fiber]
    _ = _ := referenceMarginal_quad_trace e F ψ

end

end QSampVerif.HNTest.NativeMeasurement
