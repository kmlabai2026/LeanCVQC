import Theorems.Lem_QSampVerif_NativeSourceOriginalTagSetup

set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 2900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Both original private tag laws have unit mass over their full tapes. -/
theorem nativeSourceTagProduct_probabilities (rounds bits : ℕ) :
    (∑ a : Fin rounds → Fin 8 → Axis, ∏ i, sourceDiagnosticExactLaw (a i)) = 1 ∧
      (∑ a : Fin rounds → Fin 8 → Axis, ∏ i, sourceDiagnosticRoundedLaw bits (a i)) = 1 := by
  have hExact : ∑ a : Fin 8 → Axis, sourceDiagnosticExactLaw a = 1 := by
    simp only [sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [one_div]
    exact mul_inv_cancel₀ (by positivity)
  have hRounded : ∑ a : Fin 8 → Axis, sourceDiagnosticRoundedLaw bits a = 1 := by
    simpa using (sourceDiagnosticRoundedLaw_average bits (fun _ => 1)).symm
  constructor
  · rw [← Fintype.prod_sum]
    simp only [hExact,Finset.prod_const_one]
  · rw [← Fintype.prod_sum]
    simp only [hRounded,Finset.prod_const_one]

/-- Replacing the outer private tag tickets by their exact law costs
at most the per-ticket dyadic error times the range of the payoff. -/
theorem nativeSourceTagProductPayoff_abs_le (rounds bits : ℕ) (B : ℝ)
    (F : (Fin rounds → Fin 8 → Axis) → ℝ) (hF : ∀ a, F a ∈ Set.Icc 0 B) :
    |(∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * F a) -
      (∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (a i)) * F a)| ≤
      B*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  let p (a : Fin rounds → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (a i)
  let q (a : Fin rounds → Fin 8 → Axis) := ∏ i, sourceDiagnosticRoundedLaw bits (a i)
  obtain ⟨hp,hq⟩ := nativeSourceTagProduct_probabilities rounds bits
  have h (P : (Fin rounds → Fin 8 → Axis) → ℝ) (hP : ∑ a, P a = 1) :
      (∑ a, P a * (B-F a)) = B - ∑ a, P a * F a := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hP,one_mul]
  have hFlip := sourceDiagnosticPayoff_le rounds bits B (fun a => B-F a)
    (fun a => ⟨sub_nonneg.mpr (hF a).2,sub_le_self _ (hF a).1⟩)
  change (∑ a, p a * (B-F a)) ≤ (∑ a, q a * (B-F a)) + _ at hFlip
  rw [h p hp,h q hq] at hFlip
  have hDirect := sourceDiagnosticPayoff_le rounds bits B F hF
  change (∑ a, p a * F a) ≤ (∑ a, q a * F a) + _ at hDirect
  apply abs_le.mpr
  constructor <;> linarith only [hDirect,hFlip]

/-- A bounded signed physical observation can use the exact outer tag
law while retaining the original fair keep, test and computation coins. -/
theorem nativeSourceOriginalTagSetup_signedApprox (bits rounds : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (F : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) → ℝ)
    (hF : ∀ b a, |F b a| ≤ B) :
    let U := Fin rounds → RSPAttemptSetupCoins bits
    let K := Fin rounds → NativeSourceSetupWithoutTags bits
    let e := nativeSourceSetupTagArraySplit bits rounds
    |(Fintype.card U : ℝ)⁻¹ * (∑ u : U, F (e u).1 (fun i => sampleRSPTagAxes bits ((e u).2 i))) -
      (Fintype.card K : ℝ)⁻¹ * (∑ b : K, ∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticExactLaw (a i)) * F b a)| ≤
      (2*B)*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro U K e
  rw [nativeSourceOriginalTagSetup_average bits rounds F,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  let p (a : Fin rounds → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (a i)
  let q (a : Fin rounds → Fin 8 → Axis) := ∏ i, sourceDiagnosticRoundedLaw bits (a i)
  obtain ⟨hp,hq⟩ := nativeSourceTagProduct_probabilities rounds bits
  let err := (2*B)*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹
  have hOne (b : K) : |(∑ a, q a * F b a) - (∑ a, p a * F b a)| ≤ err := by
    have h := nativeSourceTagProductPayoff_abs_le rounds bits (2*B) (fun a => F b a+B) (fun a => by
      obtain ⟨hl,hu⟩ := abs_le.mp (hF b a)
      exact ⟨by linarith,by linarith⟩)
    change |(∑ a, q a * (F b a+B)) - (∑ a, p a * (F b a+B))| ≤ err at h
    change ∑ a, p a = 1 at hp
    change ∑ a, q a = 1 at hq
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,hq,one_mul] at h
    convert h using 2 <;> ring
  calc
    _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ b : K, err := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hOne b))
    _ = err := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
      rw [inv_mul_cancel₀ (by positivity),one_mul]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
