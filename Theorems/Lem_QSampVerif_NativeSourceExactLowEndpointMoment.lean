import Theorems.Lem_QSampVerif_NativeSourceLowSetupAveraging
import Theorems.Lem_QSampVerif_NativeSourceLowSetupMoment

set_option autoImplicit false
set_option maxRecDepth 9800
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

/-- The calibrated original positive moment also controls the exact
private-tag endpoints in the Bell comparison, with one additional
rounding charge on the whole tilted expectation. -/
theorem nativeSourceExactLowEndpointMoment_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hdK : d ≤ modes.length) (s : ℝ) (hs : 0 ≤ s)
    (hr : (d : ℝ)/(2*modes.length) ∈ Set.Icc 0 1) (bound rounding : ℝ)
    (side : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) →
      (T : Finset (Fin modes.length)) → (↥T → SourceDefectFamily) → ℝ)
    (hSide : ∀ b a T f, T.card < d → side b a T f ∈ Set.Icc 0 1) :
    let K := modes.length
    let U := Fin rounds → RSPAttemptSetupCoins bits
    let B := Fin rounds → NativeSourceSetupWithoutTags bits
    let A := Fin rounds → Fin 8 → Axis
    let e := nativeSourceSetupTagArraySplit bits rounds
    let tags (u : U) (i : Fin rounds) := sampleRSPTagAxes bits ((e u).2 i)
    let pay (c : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted
      then Real.exp (s*c.failures.val) else 0
    (∀ (u : U) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
      side (e u).1 (tags u) T f ≤ ∑ a : Fin rounds → NativeSourceMarkedAdvice S κ L,
        (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
          nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
            (nativeSourceHistoryInputs_ofAdvice S κ L u (sourceStoppedCanonicalTape T f) a)) →
    sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤ bound →
    (2*Real.exp (s*d))*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ ≤ rounding →
    let r := (d : ℝ)/(2*K)
    let w (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
      (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
        Real.exp (s*nativeMarkedFamilyFailures T f right)
    (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
      w j T f * nativeSourceExactTagSetupLinear bits rounds (fun b a => side b a T f)) ≤ bound+rounding := by
  intro K U B A e tags pay hReplay hMoment hRounding r w
  let F (b : B) (a : A) := ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, w j T f * side b a T f
  let measure := nativeSourceExactTagSetupLinear bits rounds
  have hF : F = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, w j T f • (fun b a => side b a T f) := by
    funext b a
    simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hExact : measure F = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, w j T f * measure (fun b a => side b a T f) := by
    rw [hF]
    simp only [map_sum,map_smul,smul_eq_mul]
  let rounded := (Fintype.card U : ℝ)⁻¹ * ∑ u : U, F (e u).1 (tags u)
  have hRounded : rounded ≤ bound := by
    have h := nativeSourceBelowSetupMoment_le (bits := bits) S reference right P C₀ d κ L modes code clip anchor s hr
    refine le_trans ?_ (h.trans hMoment)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro T hT
    apply Finset.sum_le_sum
    intro f _
    have hLess : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (hReplay u T f hLess) (by unfold w; positivity [hr.1,sub_nonneg.mpr hr.2])
  have hApprox := (nativeSourceLowEndpointTagRounding bits rounds K d hdK r s hr hs right side hSide).trans hRounding
  have he : |rounded-measure F| ≤ rounding := by
    rw [show measure F = _ from nativeSourceExactTagSetupLinear_apply bits rounds F]
    exact hApprox
  rw [← hExact]
  have hLinear := (neg_le_abs (rounded-measure F)).trans he
  linarith only [hRounded,hLinear]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
