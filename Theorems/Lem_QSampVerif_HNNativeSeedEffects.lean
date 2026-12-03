import Theorems.Lem_QSampVerif_HNNativeEPROverlap

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexOrder

noncomputable section

/-- Computational labels with all inputs outside the active prefix zero. -/
def auxiliaryBasis {k n : ℕ} (h : k ≤ n) : Qubits k ↪ Qubits n where
  toFun i := Steane.replaceBits (Fin.castLEEmb h) (fun _ => false) i
  inj' a b hab := by
    funext j
    have he := congrFun hab (Fin.castLEEmb h j)
    simpa only [Steane.replaceBits_inside] using he

private theorem auxiliaryBasis_of_clean {k n : ℕ} (h : k ≤ n) (x : Qubits n)
    (hc : ∀ j : Fin n, k ≤ j.val → x j = false) :
    auxiliaryBasis h (x ∘ Fin.castLEEmb h) = x := by
  let e := Fin.castLEEmb h
  funext j
  change Steane.replaceBits e (fun _ => false) (x ∘ e) j = x j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact Steane.replaceBits_inside _ _ _ _
  · rw [Steane.replaceBits_outside _ _ _ _ hj, hc j]
    by_contra hlt
    have hi : j.val < k := by omega
    exact hj ⟨⟨j.val, hi⟩, Fin.ext rfl⟩

private theorem auxiliaryBasis_clean {k n : ℕ} (h : k ≤ n) (i : Qubits k)
    (j : Fin n) (hj : k ≤ j.val) : auxiliaryBasis h i j = false := by
  apply Steane.replaceBits_outside
  rintro ⟨d, hd⟩
  have hv := congrArg Fin.val hd
  change d.val = j.val at hv
  have hi := d.isLt
  omega

private theorem auxiliarySeed_single {k n : ℕ} (h : k ≤ n) (i : Qubits k) :
    auxiliarySeed h (Pi.single i 1) = Pi.single (auxiliaryBasis h i) (1 : ℂ) := by
  funext x
  by_cases hx : x = auxiliaryBasis h i
  · subst x
    have hc := auxiliaryBasis_clean h i
    have hRestrict : auxiliaryBasis h i ∘ Fin.castLEEmb h = i := by
      funext j
      exact Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) i j
    rw [auxiliarySeed, if_pos hc, hRestrict]
    simp
  · rw [auxiliarySeed, Pi.single_eq_of_ne hx]
    split
    · rename_i hc
      have hRestrict : x ∘ Fin.castLEEmb h ≠ i := by
        intro hi
        exact hx ((auxiliaryBasis_of_clean h x hc).symm.trans (congrArg (auxiliaryBasis h) hi))
      exact Pi.single_eq_of_ne hRestrict 1
    · rfl

private theorem loadX_nil {n : ℕ} (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  unfold loadX
  have hx (j : Fin n) : xmask [] (padEnc []) j = false := rfl
  simp only [hx, Bool.xor_false]

/-- Restricting the input columns of a unitary circuit to clean workspace
preserves the orthonormality of those columns. -/
theorem nativeSeedMatrix_isometry {k n : ℕ} (h : k ≤ n) (C : Layered n) :
    (nativeSeedMatrix h C)ᴴ * nativeSeedMatrix h C = 1 := by
  let step : RoundStep n := ⟨[], C, []⟩
  let U := step.responseMatrix []
  have hEntry (x : Qubits n) (i : Qubits k) :
      nativeSeedMatrix h C x i = U x (auxiliaryBasis h i) := by
    rw [nativeSeedMatrix_apply, auxiliarySeed_single]
    have hRun := congrFun (step.responseMatrix_mulVec [] (Pi.single (auxiliaryBasis h i) 1)) x
    rw [Matrix.mulVec_single_one] at hRun
    change U x (auxiliaryBasis h i) = runLayered C (loadX [] (padEnc []) (Pi.single (auxiliaryBasis h i) 1)) x at hRun
    rw [loadX_nil] at hRun
    exact hRun.symm
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hEntry]
  have hGram := congrFun (congrFun (step.responseMatrix_unitary []) (auxiliaryBasis h a)) (auxiliaryBasis h b)
  change (Uᴴ * U) (auxiliaryBasis h a) (auxiliaryBasis h b) = _ at hGram
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hGram
  rw [hGram]
  simp only [Matrix.one_apply, (auxiliaryBasis h).injective.eq_iff]

/-- The effect of selecting report rows of a clean-input native circuit. -/
def nativeSeedEffect {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  let U := reportRows (nativeSeedMatrix h C) accept
  Uᴴ * U

theorem nativeSeedEffect_complement {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    nativeSeedEffect h C (fun x => !accept x) = 1 - nativeSeedEffect h C accept := by
  rw [eq_sub_iff_add_eq, ← nativeSeedMatrix_isometry h C]
  ext a b
  simp only [nativeSeedEffect, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, reportRows,
    Matrix.of_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : accept x = true
  · simp [hx]
  · simp [Bool.eq_false_of_not_eq_true hx]

theorem nativeSeedEffect_bounded {k n : ℕ} (h : k ≤ n) (C : Layered n) (accept : Qubits n → Bool) :
    (nativeSeedEffect h C accept).PosSemidef ∧ (1 - nativeSeedEffect h C accept).PosSemidef := by
  rw [← nativeSeedEffect_complement]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _, Matrix.posSemidef_conjTranspose_mul_self _⟩

end

end QSampVerif.HNTest.NativeMeasurement
