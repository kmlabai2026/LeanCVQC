import Theorems.Lem_QSampVerif_NativeQPIPTensorAcceptance

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Physical terminal policies, private histories and wire placement can
depend on the secret tape. Only the ciphertext density is shared across
these sectors. -/
def nativeAcceptedOnTensorAverage {Θ O A B : Type*} [Fintype Θ] [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) (A × B) ℂ) :
    (Θ → Matrix A A ℂ) →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] (O → ℂ) where
  toFun copy := ∑ θ, (weight θ : ℂ) • nativeAcceptedOnTensor P (next θ) (output θ) start rounds (history θ) (fuse θ) (copy θ)
  map_add' copy other := by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' z copy := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [smul_smul, smul_smul, mul_comm]

theorem nativeAcceptedOnTensorAverage_apply {Θ O A B : Type*} [Fintype Θ] [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) (A × B) ℂ)
    (copy : Θ → Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeAcceptedOnTensorAverage P weight next output start rounds history fuse copy cipher =
      ∑ θ, (weight θ : ℂ) • nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ)
        (nativeTensorDensity (fuse θ) (copy θ) cipher) := by
  simp only [nativeAcceptedOnTensorAverage, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    nativeAcceptedOnTensor_apply]

/-- Section 13's polarization applies to the actual secret-dependent QPIP
continuation. The preparation and authentication budgets need to hold
after the original secret average, and the local preparation states can
vary with those same secrets. -/
theorem nativeAcceptedOnTensorAverage_cross_le {Θ O I A B : Type*}
    [Fintype Θ] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (weight : Θ → ℝ) (hWeight : ∀ θ, 0 ≤ weight θ)
    (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O) (kind : Θ → Transcript → Fin 3)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hChecked : ∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i), (∀ θ i, ‖u θ i‖ ≤ 1) →
      (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ N : Matrix B A ℂ,
      let ρ θ := nativeTensorDensity (fuse θ) (copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ)
      let Q (j : Fin 3) (o : O) := ∑ θ, weight θ * (nativeAcceptedOutput P (next θ)
        (fun tr => if kind θ tr = j then output θ tr else none) start rounds (history θ) (ρ θ) o).re
      ∃ q : ℝ, (∀ o, Q 0 o = q * target o) ∧
        (∑ o, Q 1 o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, Q 2 o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
        (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply acceptedPreparationCross_varyingSecrets_le S U d hS hU a b ha hb hAgree F X K L _ _
    (nativeFactorizableError J M distance h) (nativeFactorizableError_nonneg J M distance h)
  intro u hu hOuter N
  let cipher := N * (Fᴴ * X * F) * Nᴴ
  let ρ (θ : Θ) := nativeTensorDensity (fuse θ) (copywiseOuterProduct (u θ) (u θ)) cipher
  have hCipher : cipher.PosSemidef := (hX.conjTranspose_mul_mul_same F).mul_mul_conjTranspose_same N
  have hρ (θ : Θ) : (ρ θ).PosSemidef := ((copywiseOuterProduct_self_positive (u θ)).kronecker hCipher).mul_mul_conjTranspose_same (fuse θ)
  let raw (θ : Θ) (j : Fin 3) := nativeAcceptedOutput P (next θ)
    (fun tr => if kind θ tr = j then output θ tr else none) start rounds (history θ) (ρ θ)
  let Q (j : Fin 3) (o : O) : ℝ := ∑ θ, weight θ * (raw θ j o).re
  obtain ⟨q, hGood, hPrep, hAuth⟩ := hChecked u hu hOuter N
  have hNonneg (j : Fin 3) (o : O) : 0 ≤ Q j o := by
    apply Finset.sum_nonneg
    intro θ _
    exact mul_nonneg (hWeight θ) (nativeAcceptedOutput_nonneg P _ _ start rounds (history θ) (ρ θ) (hρ θ) o)
  have hOne (θ : Θ) (o : O) :
      nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o =
        (((raw θ 0 o).re + (raw θ 1 o).re + (raw θ 2 o).re : ℝ) : ℂ) := by
    have hSum := congrFun (nativeAcceptedOutput_partition P (next θ) (output θ) (kind θ) start rounds (history θ) (ρ θ)) o
    change _ = (∑ j, raw θ j) o at hSum
    rw [hSum, Finset.sum_apply, Fin.sum_univ_three]
    have hReal (j : Fin 3) : raw θ j o = ((raw θ j o).re : ℂ) :=
      nativeAcceptedOutput_positive_real P _ _ start rounds (history θ) (ρ θ) (hρ θ) o
    rw [hReal 0, hReal 1, hReal 2, ← Complex.ofReal_add, ← Complex.ofReal_add]
    simp only [Complex.ofReal_re]
  have hOut : nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
      (fun θ => copywiseOuterProduct (u θ) (u θ)) cipher = fun o => ((Q 0 o + Q 1 o + Q 2 o : ℝ) : ℂ) := by
    rw [nativeAcceptedOnTensorAverage_apply]
    funext o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ θ, (weight θ : ℂ) *
      nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o) = _
    simp only [hOne, ← Complex.ofReal_mul, ← Complex.ofReal_sum, mul_add, Finset.sum_add_distrib, Q]
  change acceptedL1 (centerAccepted (fun o => (target o : ℂ))
    (nativeAcceptedOnTensorAverage P weight next output start rounds history fuse (fun θ => copywiseOuterProduct (u θ) (u θ)) cipher)) ≤ _
  rw [hOut]
  exact factorizableNative_positive_bound J M distance h _ q target (Q 0) (Q 1) (Q 2) hTarget hNorm hGood
    (hNonneg 1) (hNonneg 2) hPrep hAuth

end

end QSampVerif.NativeFixedTranscript
