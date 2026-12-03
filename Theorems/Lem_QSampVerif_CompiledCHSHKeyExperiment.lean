import Theorems.Lem_QSampVerif_CompiledCHSHReports
import Theorems.Lem_QSampVerif_CompiledRSP

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The first response record includes the fresh key and encryption coins, and the
actual measured ciphertext answer. The question settings share one wire width. -/
abbrev CompiledCHSHRecord (S : QFHEScheme) (κ L width answers : ℕ) :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ width) × Qubits answers

/-- The physical first response on a given record, with the correct amplitude
normalization for the two independent private coin choices. -/
noncomputable def compiledCHSHFirstState {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (question : Str) (ψ : QState n)
    (record : CompiledCHSHRecord S κ L width first.outW.length) : QState n :=
  let (g, e, α) := record
  let (sk, ek) := S.gen κ L (List.ofFn g)
  let ct := S.enc κ sk question (List.ofFn e)
  let c := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹
  Complex.ofReal (Real.sqrt c) •
    project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))

def compiledCHSHFirstLabel {answers : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (record : CompiledCHSHRecord S κ L width answers) (question : Str) (decode : RSPFirstDecoder) : Str :=
  let (sk, ek) := S.gen κ L (List.ofFn record.1)
  let ct := S.enc κ sk question (List.ofFn record.2.1)
  decode S sk question (tup [ek, ct]) (List.ofFn record.2.2)

/-- The sign bit for Alice's CHSH outcome is a function of the verifier's decoded report. -/
def compiledCHSHFirstBit {answers : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (decodeBit : Str → Bool) (record : CompiledCHSHRecord S κ L width answers)
    (question : Str := []) (decode : RSPFirstDecoder := rspDefaultDecoder) : Bool :=
  decodeBit (compiledCHSHFirstLabel S κ L width record question decode)

theorem bornWeight_scaleSqrt {A : Type*} [Fintype A]
    (c : ℝ) (hc : 0 ≤ c) (ψ : A → ℂ) :
    bornWeight (Complex.ofReal (Real.sqrt c) • ψ) = c * bornWeight ψ := by
  simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hc, Finset.mul_sum]

/-- All ciphertext outcomes and all key and encryption coin choices account for
the complete input probability mass. -/
theorem compiledCHSHFirstState_sum {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (question : Str) (ψ : QState n) :
    (∑ record, bornWeight (compiledCHSHFirstState S κ L width first question ψ record)) = bornWeight ψ := by
  have hc : 0 ≤ ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ width)⁻¹ := by positivity
  simp only [compiledCHSHFirstState, Fintype.sum_prod_type,
    bornWeight_scaleSqrt _ hc, ← Finset.mul_sum, bornWeight_sum_project]
  simp_rw [show ∀ (m : Str), bornWeight (runLayered first.circ (loadX first.inW (padEnc m) ψ)) =
    bornWeight ψ from fun m => (runLayered_preserves_born_weight first.circ _).trans (bornWeight_loadX first.inW _ ψ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hg : (2 : ℝ) ^ S.genCoins κ L ≠ 0 := by positivity
  have he : (2 : ℝ) ^ S.encCoins κ width ≠ 0 := by positivity
  field_simp

open scoped Matrix in
/-- The physical key experiment's winning probability is bounded by the single
outcome-forgotten indistinguishability inequality used for compiled CHSH. -/
theorem compiledCHSH_keyExperiment_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (a b : Bool → Str) (decodeBit reportBit : Str → Bool)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide :
      let F := second.responseSign (b false) reportBit
      let G := second.responseSign (b true) reportBit
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
      let ρ (x : Bool) := ∑ r : CompiledCHSHRecord S κ L width first.outW.length,
        let φ := compiledCHSHFirstState S κ L width first (a x) ψ r
        Matrix.vecMulVec φ (star φ)
      |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    compiledCHSHReportWin second b reportBit
      (fun x r => compiledCHSHFirstBit S κ L width decodeBit r (a x) decode)
      (fun x => compiledCHSHFirstState S κ L width first (a x) ψ) ≤
        1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let φ (x : Bool) := compiledCHSHFirstState S κ L width first (a x) ψ
  have hTotal (x : Bool) : (∑ r, bornWeight (φ x r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L width first (a x) ψ).trans hψ
  exact compiledCHSHReportWin_le second b reportBit
    (fun x r => compiledCHSHFirstBit S κ L width decodeBit r (a x) decode) φ hTotal η hHide

end QSampVerif
