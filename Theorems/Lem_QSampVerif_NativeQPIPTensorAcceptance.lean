import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Fuse the copy product and ciphertext residual in their common input
coordinates before running the actual adaptive verifier suffix. -/
def nativeTensorDensity {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) : Matrix C C ℂ :=
  fuse * (copy ⊗ₖ cipher) * fuseᴴ

/-- The fusion of the copy and ciphertext densities is bilinear. -/
def nativeTensorDensityBilinear {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ :=
  let transform : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix C C ℂ := {
    toFun ρ := fuse * ρ * fuseᴴ
    map_add' ρ τ := by simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' c ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  }
  ((LinearMap.llcomp ℂ (Matrix B B ℂ) (Matrix (A × B) (A × B) ℂ) (Matrix C C ℂ)) transform).comp
    Matrix.kroneckerBilinear

theorem nativeTensorDensityBilinear_apply {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeTensorDensityBilinear fuse copy cipher = nativeTensorDensity fuse copy cipher := rfl

/-- The exact physical accepted output, viewed as a bilinear map on the
product of copy densities and the retained ciphertext density. -/
def nativeAcceptedOnTensor {O A B : Type*} [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) (A × B) ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] (O → ℂ) :=
  ((LinearMap.llcomp ℂ (Matrix B B ℂ) (Matrix (Qubits P.n) (Qubits P.n) ℂ) (O → ℂ))
    (nativeAcceptedOutput P next output start rounds history)).comp (nativeTensorDensityBilinear fuse)

theorem nativeAcceptedOnTensor_apply {O A B : Type*} [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) (A × B) ℂ)
    (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeAcceptedOnTensor P next output start rounds history fuse copy cipher =
      nativeAcceptedOutput P next output start rounds history (nativeTensorDensity fuse copy cipher) := rfl

theorem copywiseOuterProduct_self_positive {I : Type*} [Fintype I] {R : I → Type*} [∀ i, Fintype (R i)]
    (u : ∀ i, EuclideanSpace ℂ (R i)) : (copywiseOuterProduct u u).PosSemidef := by
  let v (x : ∀ i, R i) : ℂ := ∏ i, (u i).ofLp (x i)
  convert Matrix.posSemidef_vecMulVec_self_star v using 1
  ext x y
  simp only [copywiseOuterProduct, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, star_prod, Finset.prod_mul_distrib]

private theorem nativeTensorDensity_pos {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ)
    (hCopy : copy.PosSemidef) (hCipher : cipher.PosSemidef) : (nativeTensorDensity fuse copy cipher).PosSemidef :=
  (hCopy.kronecker hCipher).mul_mul_conjTranspose_same fuse

/-- The physical adaptive QPIP suffix satisfies the Section 13 signed
cross-term estimate after the measured good, preparation and authentication
classes have their corresponding native trace budgets. The accepted
partition used for polarization is the literal suffix histogram. -/
theorem nativeAcceptedOnTensor_cross_le {O I A B : Type*}
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → Fin 3)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hChecked : ∀ u : ∀ i, EuclideanSpace ℂ (R i), (∀ i, ‖u i‖ ≤ 1) →
      (∀ i, i ∉ S ∪ U → u i = a i) → ∀ N : Matrix B A ℂ,
      let ρ := nativeTensorDensity fuse (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ)
      let Q (j : Fin 3) (o : O) := (nativeAcceptedOutput P next (fun tr => if kind tr = j then output tr else none)
        start rounds history ρ o).re
      ∃ q : ℝ, (∀ o, Q 0 o = q * target o) ∧
        (∑ o, Q 1 o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, Q 2 o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOnTensor P next output start rounds history fuse (copywiseOuterProduct a b)
        (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply factorizableNative_cross_bound S U d J M distance h hS hU a b ha hb hAgree F X K L target hTarget hNorm
  intro u hu hOuter N
  let ρ := nativeTensorDensity fuse (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ)
  have hρ : ρ.PosSemidef := nativeTensorDensity_pos _ _ _ (copywiseOuterProduct_self_positive u)
    ((hX.conjTranspose_mul_mul_same F).mul_mul_conjTranspose_same N)
  let Q (j : Fin 3) := nativeAcceptedOutput P next (fun tr => if kind tr = j then output tr else none) start rounds history ρ
  obtain ⟨q, hGood, hPrep, hAuth⟩ := hChecked u hu hOuter N
  have hNonneg (j : Fin 3) (o : O) : 0 ≤ (Q j o).re :=
    nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o
  refine ⟨q, (fun o => (Q 0 o).re), (fun o => (Q 1 o).re), (fun o => (Q 2 o).re), ?_, hGood,
    hNonneg 1, hNonneg 2, hPrep, hAuth⟩
  rw [nativeAcceptedOnTensor_apply]
  change nativeAcceptedOutput P next output start rounds history ρ = _
  rw [nativeAcceptedOutput_partition P next output kind]
  funext o
  have hReal (j : Fin 3) : Q j o = ((Q j o).re : ℂ) :=
    nativeAcceptedOutput_positive_real P next _ start rounds history ρ hρ o
  change (∑ j, Q j o) = _
  rw [Fin.sum_univ_three, hReal 0, hReal 1, hReal 2, ← Complex.ofReal_add, ← Complex.ofReal_add]

end

end QSampVerif.NativeFixedTranscript
