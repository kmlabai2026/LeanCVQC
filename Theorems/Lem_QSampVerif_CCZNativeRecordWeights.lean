import Theorems.Lem_QSampVerif_CCZNativeIdealRecord
import Theorems.Lem_QSampVerif_CCZNativeReadoutWeights

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Classical

private abbrev W (m : ℕ → ℕ) (k : ℕ) := Fin (m k) → ZMod 2

/-- The hidden-read weight of a fixed outer history recursively multiplies
each local compatible-word weight. The dependent survivor bases and the
ciphertext residual do not enter this normalization. -/
noncomputable def loadedRecordWeight (m : ℕ → ℕ) (raw : ∀ k, W m k)
    (accept : ∀ k, W m k → Finset (W m k))
    (gain : ∀ k, W m k × W m k → W m k → ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → ℝ
  | _, 0, _ => 1
  | k, h+1, q =>
    (∑ z ∈ accept k (raw k), ‖gain k q.1 z‖ ^ 2) * loadedRecordWeight m raw accept gain (k+1) h q.2

theorem loadedRecordFactor_total_weight (m : ℕ → ℕ) (raw : ∀ k, W m k)
    (accept : ∀ k, W m k → Finset (W m k))
    (gain : ∀ k, W m k × W m k → W m k → ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) :
    (∑ y : FutureUseOutcomes m raw accept k h, ‖loadedRecordFactor m raw accept gain k h q y‖ ^ 2) =
      loadedRecordWeight m raw accept gain k h q := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | succ h ih =>
    let A := ↥(accept k (raw k))
    let B := FutureUseOutcomes m raw accept (k+1) h
    let f (z : A) := ‖gain k q.1 z‖ ^ 2
    let g (y : B) := ‖loadedRecordFactor m raw accept gain (k+1) h q.2 y‖ ^ 2
    have hTerm (z : A) (y : B) : ‖loadedRecordFactor m raw accept gain k (h+1) q (z,y)‖ ^ 2 = f z * g y := by
      change ‖gain k q.1 z * loadedRecordFactor m raw accept gain (k+1) h q.2 y‖ ^ 2 = _
      rw [norm_mul, mul_pow]
    change (∑ y : A × B, ‖loadedRecordFactor m raw accept gain k (h+1) q y‖ ^ 2) = _
    rw [Fintype.sum_prod_type]
    simp only [hTerm, ← Finset.mul_sum, ← Finset.sum_mul, f, g, loadedRecordWeight]
    rw [ih (k+1) q.2]
    exact congrArg (· * loadedRecordWeight m raw accept gain (k+1) h q.2)
      (Finset.sum_coe_sort (accept k (raw k)) (fun z => ‖gain k q.1 z‖ ^ 2))

end QSampVerif.CCZInjection
