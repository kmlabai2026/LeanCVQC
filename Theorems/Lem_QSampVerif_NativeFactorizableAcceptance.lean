import Theorems.Lem_QSampVerif_PreparationComposition
import Theorems.Lem_QSampVerif_TerminalDecoupling
import Theorems.Lem_QSampVerif_AuthenticationTail
import Theorems.Lem_QSampVerif_CutAndChooseColors
import Theorems.Lem_QSampVerif_SourceInstrumentComposition
import Theorems.Lem_QSampVerif_SourceFourierBudget
import Theorems.Lem_QSampVerif_NativeParameters

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Kronecker

/-- A checked prefix receives the original ciphertext reference weight. The
normalization includes its entire adaptive record and all rejected branches
that were discarded by the prefix. -/
theorem factorizablePrefix_reference_budget {A B C R : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype R] [DecidableEq B]
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (attack : Matrix B A ℂ)
    (history : SourceBranchInstrument B C R) :
    (∑ r, refMass (attack * Ω * attackᴴ) (history.op r)) ≤ refMass Ω attack :=
  referenceMass_family_le (attack * Ω * attackᴴ) (hΩ.mul_mul_conjTranspose_same attack) history.op history.gram_le

private theorem cutAndChoose_exponential (h : ℝ) (k : ℕ) (hSupport : h ≤ k) :
    (3 / 4 : ℝ)^k ≤ 2 * Real.exp (-h / 16) := by
  have hBase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  calc
    _ ≤ Real.exp (-(1 / 4)) ^ k := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(k : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-h / 16) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    _ ≤ _ := by linarith [Real.exp_pos (-h / 16)]

/-- Unsound preparation contributes at most the actual hidden-color
cut-and-choose rate times the live ciphertext reference mass. The input
records may share a joint residual quantum workspace. -/
theorem factorizablePreparationTail_le {V W R O : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W] [Fintype R] [Fintype O]
    (J n : ℕ) (h μ : ℝ) (bank : Fin J → Finset V) (support : Fin J → R → Finset V)
    (hBank : ∀ j, (bank j).card = 2 * n) (hSize : ∀ j r, h ≤ (support j r).card)
    (hSubset : ∀ j r, support j r ⊆ bank j)
    (measured : Fin J → R → V → Finset W) (color flip : Fin J → R → V → W → Bool)
    (hDetect : ∀ j r i, i ∈ support j r → ∃ w ∈ measured j r i, flip j r i w = true)
    (mass : Fin J → R → ℝ) (hMass : ∀ j r, 0 ≤ mass j r)
    (hPrefix : ∀ j, ∑ r, mass j r ≤ μ)
    (bad : Fin J → R → O → ℝ)
    (hBad : ∀ j r, ∑ o, bad j r o ≤ mass j r *
      ((∑ real ∈ (bank j).powersetCard n, trapColorsAllPass (bank j \ real)
        (cutAndChoosePasses (measured j r) (color j r) (flip j r))) / ((bank j).powersetCard n).card)) :
    (∑ j, ∑ r, ∑ o, bad j r o) ≤ (2 * J * Real.exp (-h / 16)) * μ := by
  let ε := 2 * Real.exp (-h / 16)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hOne (j : Fin J) (r : R) : ∑ o, bad j r o ≤ ε * mass j r := by
    refine (hBad j r).trans ?_
    rw [mul_comm ε]
    apply mul_le_mul_of_nonneg_left _ (hMass j r)
    exact (cutAndChoose_pauliFlags_accept_le (bank j) (support j r) n (hBank j) (hSubset j r)
      (measured j r) (color j r) (flip j r) (fun i hi => hDetect j r i hi)).trans
      (cutAndChoose_exponential h _ (hSize j r))
  calc
    _ ≤ ∑ _ : Fin J, ε * μ := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => hOne j r).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hPrefix j) hε
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]; ring

/-- Record the first high-weight decoded measurement and average over its
actual secret permutation before applying the conditional prefix budget. -/
theorem factorizableAuthenticationTail_le {V R O : Type*}
    [Fintype V] [DecidableEq V] [Fintype R] [Fintype O]
    (M n dist : ℕ) (μ : ℝ) (hV : Fintype.card V = 3 * n)
    (support free : Fin M → R → Finset V) (hSize : ∀ j r, dist ≤ (support j r).card)
    (hFree : ∀ j r, (free j r).card = 2 * n)
    (mass : Fin M → R → ℝ) (hMass : ∀ j r, 0 ≤ mass j r)
    (hPrefix : ∀ j, ∑ r, mass j r ≤ μ)
    (bad : Fin M → R → Equiv.Perm V → O → ℝ)
    (hBad : ∀ j r π, ∑ o, bad j r π o ≤
      if (support j r).map π.toEmbedding ⊆ free j r then mass j r else 0) :
    (∑ j, ∑ r, ∑ o, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π, bad j r π o) ≤
      (M * (2 / 3 : ℝ)^dist) * μ := by
  let ε := (2 / 3 : ℝ)^dist
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hOne (j : Fin M) (r : R) :
      (∑ o, (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π, bad j r π o) ≤ ε * mass j r := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_comm ε]
    exact highWeightMeasurement_mass_le n dist hV (support j r) (free j r)
      (hSize j r) (hFree j r) (mass j r) (hMass j r) (fun π => ∑ o, bad j r π o) (hBad j r)
  calc
    _ ≤ ∑ _ : Fin M, ε * μ := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => hOne j r).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hPrefix j) hε
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]; ring

/-- The accepted ideal part disappears after centering. Every positive error
contribution costs at most twice its actual trace mass. -/
theorem factorizableAccepted_centered_le {O : Type*} [Fintype O]
    (target prep auth : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hPrep : ∀ o, 0 ≤ prep o) (hAuth : ∀ o, 0 ≤ auth o)
    (q prepBound authBound : ℝ) (hP : ∑ o, prep o ≤ prepBound) (hA : ∑ o, auth o ≤ authBound) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (fun o => ((q * target o + prep o + auth o : ℝ) : ℂ))) ≤ 2 * (prepBound + authBound) := by
  let exceptional (o : O) := prep o + auth o
  have h := centeredAccepted_le_bad_mass target exceptional q hTarget hNorm
    (fun o => add_nonneg (hPrep o) (hAuth o))
  have hInput (o : O) : q * target o + exceptional o = q * target o + prep o + auth o := by
    unfold exceptional
    ring
  simp only [hInput] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [exceptional, Finset.sum_add_distrib] using add_le_add hP hA

/-- The relative terminal probability follows from its retained auxiliary
marginal. The conditional ciphertext can still be entangled with that
auxiliary system before the unchecked terminal pad is averaged. -/
theorem factorizableTerminalSample_mass {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (X : Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ)
    (aux : Matrix R R ℂ) (w : ℝ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ)
    (hMarginal : traceExtracted X = (w : ℂ) • aux) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K =
      w * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux) K := by
  let W := Fin n → ZMod 2
  let P (x z : W) := binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)
  have h := congrArg (fun X : Matrix (W × R) (W × R) ℂ => refMass X K) (unusedTerminal_pad_erasure X)
  change refMass ((1 / (Fintype.card W : ℂ)^2) •
    ∑ x : W, ∑ z : W, P x z * X * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted X) K at h
  have hScale : (1 / (Fintype.card W : ℂ)^2) = ((1 / (Fintype.card W : ℝ)^2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hMarginal, Matrix.kronecker_smul, hScale] at h
  simpa only [refMass_realScale, refMass_sum] using h

/-- The accepted contribution of the good histories has the target
proportions after the actual terminal pad average and all history refinements. -/
theorem factorizableTerminalSample_good_sum {n : ℕ} {R B H O : Type*}
    [Fintype R] [Fintype B] [Fintype H] [Fintype O] [DecidableEq R]
    (X : H → O → Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ)
    (aux : H → Matrix R R ℂ) (K : H → Matrix B ((Fin n → ZMod 2) × R) ℂ)
    (target : O → ℝ) (hMarginal : ∀ h o, traceExtracted (X h o) = (target o : ℂ) • aux h) :
    let W := Fin n → ZMod 2
    let q := ∑ h, refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux h) (K h)
    ∀ o, (∑ h, (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X h o * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (K h)) =
      q * target o := by
  dsimp only
  intro o
  simp only [factorizableTerminalSample_mass _ _ _ _ (hMarginal _ _), ← Finset.mul_sum]
  ring

/-- Section 13's native fault coefficient combines failed preparation
checks and incorrectly accepted encoded measurements. -/
noncomputable def nativeFactorizableError (J M distance : ℕ) (h : ℝ) : ℝ :=
  2 * J * Real.exp (-h / 16) + M * (2 / 3 : ℝ)^distance

theorem nativeFactorizableError_nonneg (J M distance : ℕ) (h : ℝ) :
    0 ≤ nativeFactorizableError J M distance h := by unfold nativeFactorizableError; positivity

/-- The centered bound for the actual three-way accepted partition. The
good component comes from the terminal pad identity and the two exceptions
use their physical counting estimates. -/
theorem factorizableNative_positive_bound {O : Type*} [Fintype O]
    (J M distance : ℕ) (h μ q : ℝ) (target good prep auth : O → ℝ)
    (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hGood : ∀ o, good o = q * target o)
    (hPrep : ∀ o, 0 ≤ prep o) (hAuth : ∀ o, 0 ≤ auth o)
    (hP : ∑ o, prep o ≤ (2 * J * Real.exp (-h / 16)) * μ)
    (hA : ∑ o, auth o ≤ (M * (2 / 3 : ℝ)^distance) * μ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (fun o => ((good o + prep o + auth o : ℝ) : ℂ))) ≤ 2 * nativeFactorizableError J M distance h * μ := by
  simp only [hGood, nativeFactorizableError]
  rw [mul_assoc, add_mul]
  exact factorizableAccepted_centered_le target prep auth hTarget hNorm hPrep hAuth q _ _ hP hA

/-- The positive native partition gives the correct signed cross-term bound
with the factor `4 * 16^d`, keeping both branches' individual reference weights. -/
theorem factorizableNative_cross_bound {I A B O : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype O] [DecidableEq A] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)] (S U : Finset I)
    (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (T : Matrix (∀ i, R i) (∀ i, R i) ℂ →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (hPartition : ∀ u : ∀ i, EuclideanSpace ℂ (R i),
      (∀ i, ‖u i‖ ≤ 1) → (∀ i, i ∉ S ∪ U → u i = a i) → ∀ N : Matrix B A ℂ,
      ∃ q : ℝ, ∃ good prep auth : O → ℝ,
        T (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ) =
          (fun o => ((good o + prep o + auth o : ℝ) : ℂ)) ∧
        (∀ o, good o = q * target o) ∧ (∀ o, 0 ≤ prep o) ∧ (∀ o, 0 ≤ auth o) ∧
        (∑ o, prep o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, auth o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) (T (copywiseOuterProduct a b) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply acceptedPreparationCross_le S U d hS hU a b ha hb hAgree F X K L _ T _
    (nativeFactorizableError_nonneg J M distance h)
  intro u hu hOutside N
  obtain ⟨q, good, prep, auth, he, hGood, hPrep, hAuth, hP, hA⟩ := hPartition u hu hOutside N
  rw [he]
  exact factorizableNative_positive_bound J M distance h _ q target good prep auth hTarget hNorm hGood hPrep hAuth hP hA

/-- Sum the actual centered native error over the signed source expansion.
The refined answer and Fourier factors enter before the conservative
coefficient bound used for parameter choice. -/
theorem factorizableNative_signed_expansion_bound {O H I R : Type*}
    [Fintype O] [Fintype H] [Fintype I] [Fintype R]
    (K d t J M distance : ℕ) (h : ℝ) (target : O → ℂ) (coeff : H → ℂ)
    (output : H → I → I → R → O → ℂ) (mass : H → I → R → ℝ)
    (hMass : ∀ s i r, 0 ≤ mass s i r)
    (hCross : ∀ s i j r,
      acceptedL1 (centerAccepted target (output s i j r)) ≤
        4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (mass s i r * mass s j r))
    (hW : (∑ s, ‖coeff s‖ * (∑ i, Real.sqrt (∑ r, mass s i r)) ^ 2) ≤
      (2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (2 ^ 9 * 2 * 50)^j) :
    acceptedL1 (centerAccepted target (∑ s, coeff s • ∑ i, ∑ j, ∑ r, output s i j r)) ≤
      4 * 16 ^ d * ((2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60 * j)) *
        nativeFactorizableError J M distance h :=
  centeredPreparationExpansion_le target coeff output mass hMass d _ _
    (nativeFactorizableError_nonneg J M distance h) hCross (hW.trans (preparationFullCoefficient_le K d t))

/-- The weighted native coefficient with the paper's security choices is
bounded by the explicit negative-cubic exponent. -/
theorem factorizableNative_weighted_parameter_bound (μ K h distance J M : ℕ) (B : ℝ)
    (hμ : 1 ≤ μ) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (hCountK : (K : ℝ) ≤ Real.exp (B * μ))
    (hCounts : (2 * J + M : ℝ) ≤ Real.exp (B * μ))
    (hh : μ ^ 3 ≤ h) (hDistance : μ ^ 3 ≤ distance) :
    let d := 8 * μ
    let t := 256 * d
    4 * (16 : ℝ)^d * ((2 : ℝ)^(t + 1) * ∑ j ∈ Finset.range d, (K.choose j : ℝ) * 2^(60 * j)) *
        nativeFactorizableError J M distance h ≤
      4 * Real.exp ((2569 + 9 * B) * (μ : ℝ)^2 - (μ : ℝ)^3 / 16) := by
  dsimp only
  have hBound := weighted_native_error_le μ K h distance J M B hμ hK hB hCountK hCounts hh hDistance
  have hFour := mul_le_mul_of_nonneg_left hBound (by norm_num : (0 : ℝ) ≤ 4)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, ← pow_mul, nativeFactorizableError,
    mul_assoc] using hFour

end QSampVerif
