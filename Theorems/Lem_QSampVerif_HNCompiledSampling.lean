import Theorems.Lem_QSampVerif_HNCompiledTrial
import Theorems.Lem_QSampVerif_HNTestCoins

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Decode the header of the fixed-width first question. The parser stops at
the first delimiter in a tag position. -/
def decodeFixedQuestion : Str → Str
  | true :: b :: rest => b :: decodeFixedQuestion rest
  | _ => []

private theorem decodeSelfDelim_append (s tail : Str) :
    decodeFixedQuestion (selfDelim s ++ tail) = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change b :: decodeFixedQuestion (selfDelim s ++ tail) = b :: s
    rw [ih]

theorem decodeFixedQuestion_fixedCode {n : ℕ} (width : ℕ) (q : Question n) :
    decodeFixedQuestion (q.fixedCode width) = q.code := by
  exact decodeSelfDelim_append _ _

/-- The executable finite-coin test uses the exact same private test record and
compiled interactions after sampling its question. -/
noncomputable def sampledCliffordScore {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ u : Qubits k,
    ((sourceTrial (sampleSourceCoins k u)).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

/-- The use of a bounded fair-bit sampler contributes a separate exponentially
small error to the actual compiled score, for every incoming prover state. -/
theorem sampledCliffordScore_error {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    |sampledCliffordScore S κ L k first second ψ decode -
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode| ≤
      (sourceCoinCount : ℝ) / 2 ^ k * bornWeight ψ := by
  classical
  let score (c : SourceTestCoins) : ℝ :=
    ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  let weight (c : SourceTestCoins) : ℝ :=
    (Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) / (2 ^ k : ℕ)
  let idealWeight : ℝ := 1 / Fintype.card SourceTestCoins
  have hBound (c : SourceTestCoins) : |score c| ≤ bornWeight ψ := by
    have h := ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ
    rw [abs_of_nonneg h.1]
    exact h.2
  have hFibers : (∑ u : Qubits k, score (sampleSourceCoins k u)) =
      ∑ c, (Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) * score c := by
    rw [← Fintype.sum_fiberwise (sampleSourceCoins k) (fun u => score (sampleSourceCoins k u))]
    apply Finset.sum_congr rfl
    intro c _
    calc
      _ = ∑ _i : {u : Qubits k // sampleSourceCoins k u = c}, score c :=
        Finset.sum_congr rfl fun i _ => congrArg score i.property
      _ = _ := by simp [nsmul_eq_mul]
  change |((2 : ℝ) ^ k)⁻¹ * (∑ u, score (sampleSourceCoins k u)) -
    (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c, score c)| ≤ _
  rw [hFibers, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hExact (c : SourceTestCoins) :
      ((2 : ℝ) ^ k)⁻¹ * ((Fintype.card {u : Qubits k // sampleSourceCoins k u = c} : ℝ) * score c) -
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * score c = (weight c - idealWeight) * score c := by
    simp only [weight, idealWeight, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
    ring
  simp only [hExact]
  calc
    _ ≤ ∑ c, |(weight c - idealWeight) * score c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |weight c - idealWeight| * bornWeight ψ := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hBound c) (abs_nonneg _)
    _ = (∑ c, |weight c - idealWeight|) * bornWeight ψ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by
      have hMass : 0 ≤ bornWeight ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
      apply mul_le_mul_of_nonneg_right _ hMass
      have h := sampleSourceCoins_totalVariation_le k
      change (1 / 2 : ℝ) * (∑ c, |weight c - idealWeight|) ≤ _ at h
      have hh : (2 : ℝ) * ((sourceCoinCount : ℝ) / (2 * 2 ^ k)) = (sourceCoinCount : ℝ) / 2 ^ k := by
        ring
      rw [← hh]
      linarith

/-- A fixed overhead of 120 bits suffices for the nine-qubit source alphabet.
Each additional bit halves the worst-case score error. -/
theorem sampledCliffordScore_precision_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    |sampledCliffordScore S κ L (bits + 120) first second ψ decode -
      idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode| ≤
      ((2 : ℝ) ^ bits)⁻¹ * bornWeight ψ := by
  refine (sampledCliffordScore_error S κ L _ first second ψ decode).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h : (sourceCoinCount : ℝ) ≤ 2 ^ 120 := by exact_mod_cast sourceCoinCount_le
  calc
    _ ≤ (2 : ℝ) ^ 120 / 2 ^ (bits + 120) :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

end QSampVerif.HNTest
