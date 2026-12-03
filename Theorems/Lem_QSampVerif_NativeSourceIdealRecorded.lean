import Theorems.Lem_QSampVerif_HNNativeIdealSourceKraus
import Theorems.Lem_QSampVerif_NativeSourcePolarizedMeasured

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Classical Matrix
attribute [local irreducible] nativeIdealTwirlWord nativeWordChannel nativeDephaseTwirl

/-- Each individual native ideal twirl word preserves the full clean
workspace, not just its averaged density. -/
theorem nativeIdealTwirlWord_cleanKet {n : ℕ} (ψ : QState (regularTagWidth n))
    (hψ : ∀ x j, x (cleanWire (n+1) regularTagCount j) = true → ψ x = 0)
    (c : IdealTwirlCoins) (x : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
    (hx : x (cleanWire (n+1) regularTagCount j) = true) :
    runLayered (nativeIdealTwirlWord n c) ψ x = 0 := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let ζ (w : IdealTwirlCoins) := runLayered (nativeIdealTwirlWord n w) ψ
  have hClean : RetainedCleanDensity ρ := by
    intro a b k h
    rcases h with h | h
    · simp [ρ,Matrix.vecMulVec_apply,hψ a k h]
    · simp [ρ,Matrix.vecMulVec_apply,hψ b k h]
  have h := nativeDephaseTwirl_clean ρ hClean x x j (Or.inl hx)
  rw [← nativeIdealTwirlWord_average] at h
  have hAll : ∀ w, (nativeWordChannel (nativeIdealTwirlWord n w) ρ x x).re = ‖ζ w x‖^2 := by
    intro w
    dsimp only [ρ]
    rw [nativeWordChannel_dyad,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have he := congrArg Complex.re h
  change ((((1 / 2 : ℝ)^19) • ∑ w : IdealTwirlCoins, nativeWordChannel (nativeIdealTwirlWord n w) ρ) x x).re = 0 at he
  simp only [Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,hAll] at he
  have hSum : ∑ w : IdealTwirlCoins, ‖ζ w x‖^2 = 0 :=
    (mul_eq_zero.mp he).resolve_left (by positivity)
  have hLe : ‖ζ c x‖^2 ≤ ∑ w : IdealTwirlCoins, ‖ζ w x‖^2 :=
    Finset.single_le_sum (f := fun w => ‖ζ w x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have hZero : ‖ζ c x‖ = 0 := by rw [hSum] at hLe; nlinarith [norm_nonneg (ζ c x)]
  exact norm_eq_zero.mp hZero

private theorem retainedWordOperator_mulVec {n : ℕ} (word : Layered (regularTagWidth n))
    (ψ : QState (regularTagWidth n)) :
    retainedWordOperator word *ᵥ (ψ ∘ (retainedLayoutBasis n).symm) =
      runLayered word ψ ∘ (retainedLayoutBasis n).symm := by
  rw [retainedWordOperator,Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeCircuitLinear_apply]

/-- For one original opaque reference packet and one native twirl coin
record, measuring the fresh retained label gives the exact ideal
branch ket, including the uniform coin amplitude. -/
theorem nativeIdealBranchOperator_recorded_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (r : SourceRecord S κ L first) (c : IdealTwirlCoins) (v : Qubits 9) (input : QState n) :
    let α := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (reference.fixedCode (Question.frameWidth 9)) input r
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ α)
    let word := nativeIdealTwirlWord n c ++ reconstructionCircuit (retainedLabelLayout n) axes
    nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r) *ᵥ input =
      (Real.sqrt ((1 / 2 : ℝ)^19) : ℂ) • retainedRecordedKet v (runLayered word ψ) := by
  intro α ψ word
  have hRaw : retainedRecordOperator S κ L first next anchor reference r *ᵥ input = ψ ∘ (retainedLayoutBasis n).symm := by
    rw [retainedRecordOperator_mulVec]
    rfl
  have hTwirl : ∀ x j, x (cleanWire (n+1) regularTagCount j) = true →
      runLayered (nativeIdealTwirlWord n c) ψ x = 0 :=
    nativeIdealTwirlWord_cleanKet ψ (retainedSignedDataChart_clean _) c
  simp only [nativeIdealBranchOperator,projectedTwirlOperator,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hRaw,
    retainedWordOperator_mulVec]
  have hAppend : runLayered word ψ = runLayered (reconstructionCircuit (retainedLabelLayout n) axes)
      (runLayered (nativeIdealTwirlWord n c) ψ) := List.foldl_append ..
  rw [hAppend,retainedRecordedKet_reconstruction axes v _ hTwirl]
  rfl

end QSampVerif.HNTest.NativeLabel
