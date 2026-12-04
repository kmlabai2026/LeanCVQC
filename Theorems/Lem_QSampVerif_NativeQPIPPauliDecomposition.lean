import Theorems.Lem_QSampVerif_NativeQPIPSecretAverage

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6200

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section

/-- A positive physical input has a real accepted law after the secret
average, with the same full literal replay on each original sector. -/
theorem nativeAcceptedOnTensorAverage_self_real {Θ O I A B : Type*}
    [Fintype Θ] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (u : Θ → ∀ i, EuclideanSpace ℂ (R i)) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (N : Matrix B A ℂ) (o : O) :
    let Y := nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
      (fun θ => copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ)
    Y o = ((Y o).re : ℂ) := by
  intro Y
  let cipher := N * (Fᴴ * X * F) * Nᴴ
  let ρ (θ : Θ) := nativeTensorDensity (fuse θ) (copywiseOuterProduct (u θ) (u θ)) cipher
  have hCipher : cipher.PosSemidef := (hX.conjTranspose_mul_mul_same F).mul_mul_conjTranspose_same N
  have hρ (θ : Θ) : (ρ θ).PosSemidef := ((copywiseOuterProduct_self_positive (u θ)).kronecker hCipher).mul_mul_conjTranspose_same (fuse θ)
  have hTerm (θ : Θ) : nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o =
      ((nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o).re : ℂ) :=
    nativeAcceptedOutput_positive_real P (next θ) (output θ) start rounds (history θ) (ρ θ) (hρ θ) o
  unfold Y
  rw [nativeAcceptedOnTensorAverage_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let p (θ : Θ) := nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o
  have hSum : (∑ θ, (weight θ : ℂ) * p θ) = (∑ θ, weight θ * (p θ).re : ℝ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro θ _
    rw [Complex.ofReal_mul,← hTerm θ]
  change (∑ θ, (weight θ : ℂ) * p θ) = (∑ θ, (weight θ : ℂ) * p θ).re
  rw [hSum,Complex.ofReal_re]

/-- The preparation polarization bound applies to a decomposition of
the actual accepted output obtained by its private Pauli expansion.
Each original raw response can contribute to several terms of that law. -/
theorem nativeAcceptedOnTensorAverage_cross_of_pauliDecomposition {Θ O I A B : Type*}
    [Fintype Θ] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hChecked : ∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i), (∀ θ i, ‖u θ i‖ ≤ 1) →
      (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ N : Matrix B A ℂ,
      let Y := nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
        (fun θ => copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ)
      ∃ (q : ℝ) (prep auth : O → ℝ),
        (∀ o, (Y o).re = q * target o + prep o + auth o) ∧
        (∀ o, 0 ≤ prep o) ∧ (∀ o, 0 ≤ auth o) ∧
        (∑ o, prep o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, auth o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
        (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply acceptedPreparationCross_varyingSecrets_le S U d hS hU a b ha hb hAgree F X K L _ _
    (nativeFactorizableError J M distance h) (nativeFactorizableError_nonneg J M distance h)
  intro u hu hOuter N
  obtain ⟨q,prep,auth,hLaw,hPrepPos,hAuthPos,hPrep,hAuth⟩ := hChecked u hu hOuter N
  let Y := nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
    (fun θ => copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ)
  have hY : Y = fun o => ((q * target o + prep o + auth o : ℝ) : ℂ) := by
    funext o
    have hReal : Y o = ((Y o).re : ℂ) :=
      nativeAcceptedOnTensorAverage_self_real (R := R) P weight next output start rounds history fuse u F X hX N o
    exact hReal.trans (congrArg Complex.ofReal (hLaw o))
  change acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤ _
  rw [hY]
  exact factorizableNative_positive_bound J M distance h _ q target (fun o => q * target o) prep auth
    hTarget hNorm (fun _ => rfl) hPrepPos hAuthPos hPrep hAuth

end

end QSampVerif.NativeFixedTranscript
