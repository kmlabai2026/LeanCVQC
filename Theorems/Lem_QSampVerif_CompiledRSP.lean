import Theorems.Lem_QSampVerif_SourceBank
import Theorems.Lem_QSampVerif_ChosenChallenge

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Decode a first report using the secret key, fixed plaintext question,
and original public packet, in addition to the raw measured report. -/
abbrev RSPFirstDecoder := QFHEScheme → Str → Str → Str → Str → Str

def rspDefaultDecoder : RSPFirstDecoder := fun S sk _ _ raw => S.dec sk raw

/-- The classical question sampler, preparation embedding and acceptance predicate of
the compiled test used in Section 12. The concrete HN game supplies these algorithms. -/
structure RSPQuestionSet where
  testCoins : ℕ
  sampleTest : Qubits testCoins → Str × Str
  preparationQuestion : (Fin 9 → Fin 5) → Str
  accepts : Str → Str → Str → Str → Bool
  decodeFirst : RSPFirstDecoder := rspDefaultDecoder

/-- A test's first message includes a fresh encryption of the first question and the
public evaluation key. The second question is sent in the clear. -/
def RSPQuestionSet.testParty (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek a b : Str) : ClassicalParty where
  coins := fun tr => if tr.isEmpty then S.encCoins κ a.length else 0
  msg := fun tr e => if tr.isEmpty then tup [ek, S.enc κ sk a (List.ofFn e)] else b
  out := fun
    | [(packet, α), (_, γ)] => some [Q.accepts a b (Q.decodeFirst S sk a packet α) γ]
    | _ => none

/-- A preparation ends after the identical first exchange and stores the decoded answer
in the verifier's private record. The second test operation is omitted entirely. -/
def RSPQuestionSet.preparationParty (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek : Str) (W : Fin 9 → Fin 5) : ClassicalParty where
  coins := fun _ => S.encCoins κ (Q.preparationQuestion W).length
  msg := fun _ e => tup [ek, S.enc κ sk (Q.preparationQuestion W) (List.ofFn e)]
  out := fun
    | [(packet, α)] => some (Q.decodeFirst S sk (Q.preparationQuestion W) packet α)
    | _ => none

theorem RSPQuestionSet.test_prepare_first_coins (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek b : Str) (W : Fin 9 → Fin 5) :
    (Q.testParty S κ sk ek (Q.preparationQuestion W) b).coins [] =
      (Q.preparationParty S κ sk ek W).coins [] := rfl

/-- Neither the initial message nor the first response circuit discloses whether a
test will continue or a preparation will retain the post-response memory. -/
theorem RSPQuestionSet.test_prepare_first_msg (Q : RSPQuestionSet) (S : QFHEScheme) (κ : ℕ)
    (sk ek b : Str) (W : Fin 9 → Fin 5)
    (e : Qubits (S.encCoins κ (Q.preparationQuestion W).length)) :
    (Q.testParty S κ sk ek (Q.preparationQuestion W) b).msg [] e =
      (Q.preparationParty S κ sk ek W).msg [] e := rfl

/-- The complete test score, including fresh independent keys and the coins used to
sample the questions. The incoming prover state may be unnormalized. -/
noncomputable def RSPQuestionSet.testScore {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ Q.testCoins)⁻¹ * ∑ t : Qubits Q.testCoins,
      let (a, b) := Q.sampleTest t
      runFrom (Q.testParty S κ sk ek a b) ⟨n, [first, second]⟩ (some [true]) 0 2 [] ψ

/-- The post-first-response density for a decoded label and a predicate on public
records. A singleton predicate retains a specified evaluation key, ciphertext
question and ciphertext answer. The sum keeps the actual mass of the selected branch. -/
noncomputable def RSPQuestionSet.preparationBranch {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Str)
    (publicFilter : Str → Str → Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let a := Q.preparationQuestion W
  ((2 : ℂ) ^ S.genCoins κ L)⁻¹ • ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℂ) ^ S.encCoins κ a.length)⁻¹ • ∑ e : Qubits (S.encCoins κ a.length),
      let ct := S.enc κ sk a (List.ofFn e)
      let left := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ)
      ∑ α : Qubits first.outW.length,
        if publicFilter ek ct (List.ofFn α) = true ∧ Q.decodeFirst S sk a (tup [ek, ct]) (List.ofFn α) = v then
          let state := project first.outW α left
          Matrix.vecMulVec state (star state)
        else 0

/-- The actual decoded label distribution when the first exchange is used as a preparation. -/
noncomputable def RSPQuestionSet.preparationOutcome {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Option Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    runFrom (Q.preparationParty S κ sk ek W) ⟨n, [first]⟩ v 0 1 [] ψ

private theorem uniformAverage_const (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ _ : Qubits n, x = x := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ n ≠ 0)]

private theorem one_outcome_mass_le (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) (ψ : QState P.n) :
    runFrom A P z i k tr ψ ≤ bornWeight ψ := by
  have hAll := runFrom_hasSum A P i k tr ψ
  have h := hAll.summable.sum_le_tsum {z} (fun z' _ => runFrom_nonneg A P z' i k tr ψ)
  simpa only [Finset.sum_singleton, hAll.tsum_eq] using h

theorem RSPQuestionSet.testScore_bounds {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) :
    0 ≤ Q.testScore S κ L first second ψ ∧ Q.testScore S κ L first second ψ ≤ bornWeight ψ := by
  unfold RSPQuestionSet.testScore
  constructor
  · apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro g _
    dsimp only
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro t _
    exact runFrom_nonneg _ _ _ _ _ _ _
  · rw [← uniformAverage_const (S.genCoins κ L) (bornWeight ψ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro g _
    dsimp only
    rw [← uniformAverage_const Q.testCoins (bornWeight ψ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun _ _ => one_outcome_mass_le _ _ _ _ _ _ _

theorem RSPQuestionSet.preparationOutcome_hasSum {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) :
    HasSum (Q.preparationOutcome S κ L first ψ W) (bornWeight ψ) := by
  rw [← uniformAverage_const (S.genCoins κ L) (bornWeight ψ)]
  unfold RSPQuestionSet.preparationOutcome
  exact (hasSum_sum fun _ _ => runFrom_hasSum _ _ _ _ _ _).mul_left _

private theorem pureDensity_trace {n : ℕ} (ψ : QState n) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = bornWeight ψ := by
  have h := refMass_ket ψ (1 : Matrix (Qubits n) (Qubits n) ℂ)
  simpa only [refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mulVec] using h

private theorem traceUniformAverage {A : Type*} [Fintype A] (d : ℕ) (X : Qubits d → Matrix A A ℂ) :
    (((2 : ℂ) ^ d)⁻¹ • ∑ e, X e).trace.re = ((2 : ℝ) ^ d)⁻¹ * ∑ e, (X e).trace.re := by
  have hScale : ((2 : ℂ) ^ d)⁻¹ = Complex.ofReal (((2 : ℝ) ^ d)⁻¹) := by push_cast; rfl
  rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, hScale, Complex.re_ofReal_mul, Complex.re_sum]

theorem RSPQuestionSet.preparationBranch_trace {n : ℕ} (Q : RSPQuestionSet) (S : QFHEScheme)
    (κ L : ℕ) (first : RoundStep n) (ψ : QState n) (W : Fin 9 → Fin 5) (v : Str) :
    (Q.preparationBranch S κ L first ψ W v (fun _ _ _ => true)).trace.re =
      Q.preparationOutcome S κ L first ψ W (some v) := by
  unfold RSPQuestionSet.preparationBranch RSPQuestionSet.preparationOutcome
  rw [traceUniformAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  dsimp only
  rw [traceUniformAverage, runFrom]
  simp only [List.getElem?_cons_zero, runFrom, RSPQuestionSet.preparationParty, List.nil_append, Option.some.injEq]
  congr 1
  simp only [Matrix.trace_sum, Complex.re_sum, true_and]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  split_ifs
  · rw [mul_one]
    exact pureDensity_trace _
  · rw [mul_zero, Matrix.trace_zero, Complex.zero_re]

end QSampVerif
