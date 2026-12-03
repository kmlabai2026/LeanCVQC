import Theorems.Lem_QSampVerif_HNNativeSourceKraus

set_option autoImplicit false
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePauliTag
open scoped Matrix Kronecker

/-- The complete conjugation-aware fresh-answer measurement sums to the
identity on the retained data, flag, and arbitrary residual memory. -/
theorem sourceExtractionProjector_sum {M : Type*} [DecidableEq M] (axes : Fin 9 → Axis) :
    (∑ v : Qubits 9, sourceExtractionProjector axes v M) = 1 := by
  have hBase := sourceBankState_sum axes
  have hStar : (∑ v : Qubits 9, (sourceBankState axes v).map star) = 1 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.map_apply, ← star_sum]
    have h := congrArg (fun X : Matrix (Qubits 9) (Qubits 9) ℂ => star (X x y)) hBase
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  have hSum (b : Bool) (A : Qubits 9 → Matrix (Qubits 9) (Qubits 9) ℂ) :
      (∑ v, A v ⊗ₖ flagProjector M b) = (∑ v, A v) ⊗ₖ flagProjector M b := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have hFlags : flagProjector M false + flagProjector M true = 1 := by
    ext ⟨b, x⟩ ⟨c, y⟩
    by_cases h : (b, x) = (c, y)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      cases b <;> simp [flagProjector]
    · simp [flagProjector, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  unfold sourceExtractionProjector
  rw [Finset.sum_add_distrib, hSum, hSum, hBase, hStar, ← Matrix.kronecker_add, hFlags, Matrix.one_kronecker_one]

/-- The nineteen uniform private bits of the native ideal twirl choose
eighteen data Paulis and one separate flag phase. -/
abbrev IdealTwirlCoins := Bool × Qubits 18

def nativeIdealTwirlWord (n : ℕ) (r : IdealTwirlCoins) : Layered (regularTagWidth n) :=
  nativeTwirlPrefixWord n 18 r.2 ++ (if r.1 then bitPhaseWord (retainedFlagWire n) else [])

theorem nativeIdealTwirlWord_average {n : ℕ} (ρ : RetainedDensity n) :
    ((1 / 2 : ℝ)^19) • ∑ r : IdealTwirlCoins, nativeWordChannel (nativeIdealTwirlWord n r) ρ =
      nativeDephaseTwirl ρ := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, show (19 : ℕ) = 18 + 1 by decide, pow_succ', ← smul_smul]
  simp only [nativeIdealTwirlWord, nativeWordChannel_append, LinearMap.comp_apply, Bool.false_eq_true, if_true,
    if_false, nativeWordChannel_nil, LinearMap.id_apply, ← map_sum]
  rw [smul_add, ← map_smul, nativeTwirlPrefix_average]
  unfold nativeDephaseTwirl fairNativeWord
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, add_comm]

/-- The Kraus matrix of a literal native word on data, flag and the same
arbitrary memory basis used by the real preparation operators. -/
noncomputable def retainedWordOperator {n : ℕ} (c : Layered (regularTagWidth n)) :
    Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  ((nativeCircuitLinear c).toMatrix').submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm

theorem retainedWordOperator_unitary {n : ℕ} (c : Layered (regularTagWidth n)) :
    (retainedWordOperator c)ᴴ * retainedWordOperator c = 1 := by
  let U := (nativeCircuitLinear c).toMatrix'
  have h : Uᴴ * U = 1 := (⟨[], c, []⟩ : RoundStep (regularTagWidth n)).responseMatrix_unitary []
  unfold retainedWordOperator
  change (U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm)ᴴ *
    U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

theorem retainedWordOperator_conjugation {n : ℕ} (c : Layered (regularTagWidth n)) (ρ : RetainedDensity n) :
    retainedWordOperator c * retainedLayoutMatrix ρ * (retainedWordOperator c)ᴴ =
      retainedLayoutMatrix (nativeWordChannel c ρ) := by
  let U := (nativeCircuitLinear c).toMatrix'
  change U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm *
      ρ.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm *
      (U.submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm)ᴴ =
        (U * ρ * Uᴴ).submatrix (retainedLayoutBasis n).symm (retainedLayoutBasis n).symm
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem retainedLayoutMatrix_sum {n : ℕ} {I : Type*} [Fintype I] (ρ : I → RetainedDensity n) :
    retainedLayoutMatrix (∑ i, ρ i) = ∑ i, retainedLayoutMatrix (ρ i) := by
  ext x y
  simp only [retainedLayoutMatrix, Matrix.submatrix_apply, Matrix.sum_apply]

/-- The native twirl mixture on the physical retained layout coincides with
the same fixed reference channel operation used in the ideal formula. -/
theorem retainedIdealTwirlWord_average {n : ℕ} (ρ : RetainedDensity n) :
    ((1 / 2 : ℝ)^19) • ∑ r : IdealTwirlCoins,
      retainedWordOperator (nativeIdealTwirlWord n r) * retainedLayoutMatrix ρ *
        (retainedWordOperator (nativeIdealTwirlWord n r))ᴴ =
      dephaseDepolarizedSource (retainedLayoutMatrix ρ) := by
  simp only [retainedWordOperator_conjugation, ← retainedLayoutMatrix_sum]
  have hScalar (c : ℝ) (X : RetainedDensity n) :
      c • retainedLayoutMatrix X = retainedLayoutMatrix (c • X) := rfl
  rw [hScalar, nativeIdealTwirlWord_average]
  exact nativeDephaseTwirl_eq_ideal ρ

end QSampVerif.HNTest.NativeLabel
