import Theorems.Lem_QSampVerif_CCZNativeOriginalReplay

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical

universe u

private abbrev W (m : ℕ → ℕ) (k : ℕ) := Fin (m k) → ZMod 2

/-- Multiply the scalar from each literal shifted read, following the same
dependent mask and accepted-word tapes as the physical plaintext suffix. -/
def loadedRecordFactor (m : ℕ → ℕ)
    (raw : ∀ k, W m k) (accept : ∀ k, W m k → Finset (W m k))
    (gain : ∀ k, W m k × W m k → W m k → ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → FutureUseOutcomes m raw accept k h → ℂ
  | _, 0, _, _ => 1
  | k, h+1, q, y => gain k q.1 y.1 * loadedRecordFactor m raw accept gain (k+1) h q.2 y.2

private theorem loadedSuffixPlain_smul (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix (W m k × V (k+1)) (V k) ℂ)
    (raw : ∀ k, W m k) (accept : ∀ k, W m k → Finset (W m k))
    (k h : ℕ) (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (a : ℂ) (ψ : V k → ℂ) :
    loadedSuffixPlain m V U raw accept k h q y (a • ψ) =
      a • loadedSuffixPlain m V U raw accept k h q y ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2
      (measuredWordSlice ((y.1 : W m k) + q.1.1) *ᵥ (U k *ᵥ (a • ψ))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]
    rfl

/-- The ideal accepted-branch recursion at the original mask/outcome tapes.
Every checked local slice is evaluated on its ideal incoming state, so an
independent residual can remain entirely outside the branch normalization. -/
theorem loadedSuffixPlain_idealRecord (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (U : ∀ j, Matrix (W m j × V (j+1)) (V j) ℂ)
    (raw : ∀ j, W m j) (accept : ∀ j, W m j → Finset (W m j))
    (ideal : ∀ j, V j → ℂ) (gain : ∀ j, W m j × W m j → W m j → ℂ)
    (good : ∀ j, W m j × W m j → Prop)
    (k h : ℕ) (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (goodTail : (k h : ℕ) → FutureUseMasks m k h → Prop)
    (hGood : ∀ j t (f : FutureUseMasks m j (t+1)),
      goodTail j (t+1) f → good j f.1 ∧ goodTail (j+1) t f.2)
    (hq : goodTail k h q)
    (hStep : ∀ j f (z : ↥(accept j (raw j))), good j f →
      measuredWordSlice ((z : W m j) + f.1) *ᵥ (U j *ᵥ ideal j) = gain j f z • ideal (j+1)) :
    loadedSuffixPlain m V U raw accept k h q y (ideal k) =
      loadedRecordFactor m raw accept gain k h q y • ideal (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero =>
    change ideal k = (1 : ℂ) • ideal k
    rw [one_smul]
  | succ h ih =>
    have hg := hGood k h q hq
    change loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2
        (measuredWordSlice ((y.1 : W m k) + q.1.1) *ᵥ (U k *ᵥ ideal k)) =
      (gain k q.1 y.1 * loadedRecordFactor m raw accept gain (k+1) h q.2 y.2) •
        ideal (physicalReadPathEnd (k+1) h)
    rw [hStep k q.1 y.1 hg.1, loadedSuffixPlain_smul, ih (k+1) q.2 y.2 hg.2, smul_smul]

private theorem amplitudeDensity_recordScale {A : Type*} (a : ℂ) (φ : A → ℂ) :
    amplitudeDensity (a • φ) = (a * star a) • amplitudeDensity φ := by
  ext i j
  simp only [amplitudeDensity, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, star_mul]
  ring

/-- Sum all compatible hidden words of a single complete outer history.
The raw-record-dependent residual and final pad act on one fixed ideal
density, scaled by the total weight of the hidden words. -/
theorem loadedSuffixPlain_sum_recordDensity (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix (W m k × V (k+1)) (V k) ℂ)
    (raw : ∀ k, W m k) (accept : ∀ k, W m k → Finset (W m k))
    (gain : ∀ k, W m k × W m k → W m k → ℂ) (k h : ℕ) (q : FutureUseMasks m k h)
    (ψ : V k → ℂ) (φ : V (physicalReadPathEnd k h) → ℂ)
    (hIdeal : ∀ y : FutureUseOutcomes m raw accept k h,
      loadedSuffixPlain m V U raw accept k h q y ψ = loadedRecordFactor m raw accept gain k h q y • φ)
    {A : Type*} (G : Matrix A (V (physicalReadPathEnd k h)) ℂ) :
    (∑ y : FutureUseOutcomes m raw accept k h, amplitudeDensity (G *ᵥ loadedSuffixPlain m V U raw accept k h q y ψ)) =
      (∑ y : FutureUseOutcomes m raw accept k h,
        let c := loadedRecordFactor m raw accept gain k h q y
        c * star c) • amplitudeDensity (G *ᵥ φ) := by
  simp only [hIdeal, Matrix.mulVec_smul, amplitudeDensity_recordScale, Finset.sum_smul]

end QSampVerif.CCZInjection
