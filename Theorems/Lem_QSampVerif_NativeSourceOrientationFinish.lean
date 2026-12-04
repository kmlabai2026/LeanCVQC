import Theorems.Lem_QSampVerif_NativeSourceOrientationHistory
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms NativeMeasurement
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

/-- The actual ordered core marginal preserves positivity for arbitrary
incoming density, including entangled prior source work. -/
theorem referenceMarginal_posSemidef {n k : ℕ} (w : Fin k ↪ Fin n)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.PosSemidef) :
    (referenceMarginal w ρ).PosSemidef := by
  let E := wireSubsetBasisEquiv w
  let T := {j : Fin n // j ∉ Set.range w} → Bool
  let C (z : T) (u : Qubits k) := E.symm (u,z)
  have h : referenceMarginal w ρ = ∑ z : T, ρ.submatrix (C z) (C z) := by
    ext u v
    simp only [referenceMarginal, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply, C, E]
    apply Finset.sum_congr
    · ext z
      simp only [Finset.mem_univ]
    · intro z _
      rfl
  rw [h]
  exact Matrix.posSemidef_sum _ fun z _ => hρ.submatrix (C z)

private theorem sourceEffectTrace_nonneg {A : Type*} [Fintype A]
    (E ρ : Matrix A A ℂ) (hE : E.PosSemidef) (hρ : ρ.PosSemidef) : 0 ≤ (E * ρ).trace.re := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [hB,Matrix.star_eq_conjTranspose,Matrix.trace_mul_cycle]
  rw [Matrix.trace_mul_comm (ρ * Bᴴ) B,← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same B).trace_nonneg).1

private abbrev SourceEndTape (k : ℕ) := NativeSourceUnreadBank k k → Qubits 9

private def sourceEndTapeCore {A : Type*} (k : ℕ) : A → A × SourceEndTape k :=
  fun x => (x,fun _ _ => false)

private noncomputable def sourceFixedFinishDensity {n k : ℕ}
    (T : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    Matrix (Qubits (nativeSourceWidth n k) × SourceEndTape k) (Qubits (nativeSourceWidth n k) × SourceEndTape k) ℂ →ₗ[ℝ]
      Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ where
  toFun ρ := T * ρ.submatrix (sourceEndTapeCore k) (sourceEndTapeCore k) * Tᴴ
  map_add' a b := by
    change T * (a.submatrix _ _ + b.submatrix _ _) * Tᴴ = _
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t a := by
    change T * (t • a.submatrix _ _) * Tᴴ = _
    rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

/-- Apply the original fixed trailing physical responses and the
adaptive effect on the ordered prover core. All spent supply banks
have their original one-dimensional end chart. -/
noncomputable def nativeSourceOrientationFinish (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord)
    (T : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    Matrix (Qubits (nativeSourceWidth n k) × SourceEndTape k) (Qubits (nativeSourceWidth n k) × SourceEndTape k) ℂ →ₗ[ℝ] ℝ :=
  (nativeSourceHistoryObservable n k effect).comp ((Finsupp.lsingle history).comp (sourceFixedFinishDensity T))

private theorem nativeSourceOrientationFinish_nonneg {n k : ℕ}
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (h : List NativeSourcePublicRecord) (hEffect : (effect h).PosSemidef)
    (T : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (ρ : Matrix (Qubits (nativeSourceWidth n k) × SourceEndTape k) (Qubits (nativeSourceWidth n k) × SourceEndTape k) ℂ)
    (hρ : ρ.PosSemidef) : 0 ≤ nativeSourceOrientationFinish n k effect h T ρ := by
  simp only [nativeSourceOrientationFinish,LinearMap.comp_apply,Finsupp.lsingle_apply,nativeSourceHistoryObservable,
    Finsupp.lsum_single]
  apply sourceEffectTrace_nonneg _ _ hEffect
  apply referenceMarginal_posSemidef
  exact (hρ.submatrix (sourceEndTapeCore k)).mul_mul_conjTranspose_same T

theorem nativeSourceOrientationFinish_monotone (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (h : List NativeSourcePublicRecord) (hEffect : (effect h).PosSemidef)
    (T : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    Monotone (nativeSourceOrientationFinish n k effect h T) := by
  intro x y hxy
  have hNonneg := nativeSourceOrientationFinish_nonneg effect h hEffect T (y-x) (Matrix.le_iff.mp hxy)
  rw [map_sub] at hNonneg
  exact sub_nonneg.mp hNonneg

theorem nativeSourceOrientationFinish_eval (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (h : List NativeSourcePublicRecord) (T ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (supplied : Fin k → Matrix (Qubits 9) (Qubits 9) ℂ) :
    nativeSourceOrientationFinish n k effect h T (ρ ⊗ₖ nativeSourceUnreadBankInput supplied k) =
      nativeSourceHistoryObservable n k effect (Finsupp.single h (T * ρ * Tᴴ)) := by
  have hρ : (ρ ⊗ₖ nativeSourceUnreadBankInput supplied k).submatrix (sourceEndTapeCore k) (sourceEndTapeCore k) = ρ := by
    ext x y
    change ρ x y * nativeSourceUnreadBankInput supplied k _ _ = ρ x y
    rw [nativeSourceUnreadBankInput_done,mul_one]
  simp only [nativeSourceOrientationFinish,LinearMap.comp_apply,Finsupp.lsingle_apply]
  change nativeSourceHistoryObservable n k effect (Finsupp.single h
    (T * (ρ ⊗ₖ nativeSourceUnreadBankInput supplied k).submatrix (sourceEndTapeCore k) (sourceEndTapeCore k) * Tᴴ)) = _
  rw [hρ]

end QSampVerif.HNTest.NativeLabel
