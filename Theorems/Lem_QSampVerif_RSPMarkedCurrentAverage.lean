import Theorems.Lem_QSampVerif_RSPMarkedQuantumPrefix

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

private theorem independentTapeCurrent_average {I A X : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (j : I) (μ : A → ℝ) (hNorm : ∑ a, μ a = 1) (state : (I → A) → X) (score : X → A → ℝ)
    (hState : ∀ x y, (∀ i, i ≠ j → x i = y i) → state x = state y) :
    (∑ x, (∏ i, μ (x i)) * score (state x) (x j)) =
      ∑ x, (∏ i, μ (x i)) * ∑ a, μ a * score (state x) a := by
  let p (x : I → A) := ∏ i, μ (x i)
  let f (x : I → A) (a : A) := score (state x) a
  let g (a b : A) : ℝ := if b = a then 1 else 0
  have hFactor (a : A) : (∑ x, p x * f x a * g a (x j)) = ∑ x, p x * (μ a * f x a) := by
    rw [independentTapeCoordinate_factor j μ (g a) (f · a) hNorm
      (fun x y h => congrArg (fun s => score s a) (hState x y h))]
    simp only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hPoint (x : I → A) : (∑ a, p x * f x a * g a (x j)) = p x * f x (x j) := by
    simp only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  change (∑ x, p x * f x (x j)) = ∑ x, p x * ∑ a, μ a * f x a
  simp_rw [← hPoint,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hFactor]
  rw [Finset.sum_comm]

/-- The entire fresh original attempt block is independent of the
carried chronological state. The current score may use both the actual
state and all six parsed fields, including both cryptographic seeds. -/
theorem rspRunMarkedPrefix_currentBlock_average {X : Type*} (S : QFHEScheme) (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (j : Fin N) (aux : RSPMarkedTape modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (score : X → RSPAttemptCoins S κ L bits → ℝ) :
    let W := rspAttemptCoinWidth S κ L bits
    let e := rspCoinTapeBlocks N W
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let state (blocks : Fin N → Qubits W) := rspRunMarkedPrefix C₀ d modes
      (fun i => rspAttemptCoinsAt S κ L bits i (List.ofFn (e.symm blocks))) aux stage initial j.val
    (∑ blocks, (∏ i, μ (blocks i)) * score (state blocks)
      (rspAttemptCoinsAt S κ L bits 0 (List.ofFn (blocks j)))) =
      ∑ blocks, (∏ i, μ (blocks i)) *
        (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags =>
          rspFairAverage fun equatorial => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
            score (state blocks) ⟨keep,test,tags,equatorial,keygen,encrypt⟩) := by
  intro W e μ state
  have hNorm : ∑ a, μ a = 1 := by
    simpa only [μ,rspFairAverage,Finset.mul_sum,mul_one] using (rspFairAverage_const W 1)
  have hState (a b : Fin N → Qubits W) (h : ∀ i, i ≠ j → a i = b i) : state a = state b := by
    have hUpdate : Function.update b j (a j) = a := by
      funext i
      by_cases hi : i = j
      · subst i
        rw [Function.update_self]
      · rw [Function.update_of_ne hi, h i hi]
    have he := rspRunMarkedPrefix_update_future S κ L bits C₀ d j.val N modes b j (a j) le_rfl aux stage initial
    dsimp only at he
    rw [hUpdate] at he
    exact he
  rw [independentTapeCurrent_average j μ hNorm state
    (fun x a => score x (rspAttemptCoinsAt S κ L bits 0 (List.ofFn a))) hState]
  apply Finset.sum_congr rfl
  intro blocks _
  apply congrArg ((∏ i, μ (blocks i)) * ·)
  have hAverage (g : Qubits W → ℝ) : (∑ a, μ a * g a) = rspFairAverage g := by
    simp only [μ,rspFairAverage,Finset.mul_sum]
  rw [hAverage]
  exact rspAttemptCoinBlock_average S κ L bits (score (state blocks))

/-- The same exact factorization holds for the next unused rounded
mark and family at its original retained rank. -/
theorem rspRunMarkedPrefix_roundedCurrent_average {X : Type*} {S : QFHEScheme} {κ L bits families : ℕ}
    (C₀ d n : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (decodeFamily : Fin families → SourceDefectFamily) (coeff : Fin families → ℝ) (C r : ℝ) (precision : ℕ)
    (hC : 0 < C) (hCoeff : (∑ j, |coeff j|) ≤ C) (hr : r ∈ Set.Icc 0 1) (j : Fin modes.length)
    (stage : ℕ → RSPAttemptRequest → RSPAttemptCoins S κ L bits → (Bool × Option SourceDefectFamily) →
      SourceSubstitution SourceDefectFamily → X → X)
    (initial : X) (score : X → Bool × Option (Fin families) → ℝ)
    (hLimit : rspIndexedMarkedKept C₀ modes.length d coins n ≤ j.val) :
    let μ := sourceMarkRounded coeff C r precision
    let state (z : Fin modes.length → Bool × Option (Fin families)) := rspRunMarkedPrefix C₀ d modes coins
      ⟨fun i => (z i).1, fun i => (z i).2.map decodeFamily⟩ stage initial n
    (∑ z, (∏ i, μ (z i)) * score (state z) (z j)) =
      ∑ z, (∏ i, μ (z i)) * ∑ a, μ a * score (state z) a := by
  intro μ state
  refine independentTapeCurrent_average j μ (sourceMarkRounded_sum coeff C r hC hCoeff hr.1 hr.2 precision)
    state score ?_
  intro a b hSame
  apply rspRunMarkedPrefix_unreached_slots C₀ d j.val n modes coins _ _ stage initial _ _ hLimit
  · intro i hi
    exact congrArg Prod.fst (hSame i (Fin.ne_of_lt hi))
  · intro i hi
    exact congrArg (fun p => p.2.map decodeFamily) (hSame i (Fin.ne_of_lt hi))

end QSampVerif.HNTest
