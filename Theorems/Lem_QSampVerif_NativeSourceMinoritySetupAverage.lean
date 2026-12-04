import Theorems.Lem_QSampVerif_NativeSourceMinorityAveragedTerms
import Theorems.Lem_QSampVerif_NativeSourceLowSetupMoment

set_option autoImplicit false
set_option maxRecDepth 10800
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators

private theorem sum_sourceMarkedSetup {Θ : Type*} [Fintype Θ] {K d : ℕ}
    (u : ℝ) (w : ℕ → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
    (v : Θ → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ) :
    (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, w j T f * (u * ∑ θ : Θ, v θ T f)) =
      u * ∑ θ : Θ, ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, w j T f * v θ T f := by
  let value (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (θ : Θ) := w j T f * v θ T f
  calc
    _ = u * ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, ∑ θ : Θ, value j T f θ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro θ _
      unfold value
      ring
    _ = _ := by
      apply congrArg (fun z : ℝ => u*z)
      have h (j : ℕ) : (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, ∑ θ : Θ, value j T f θ) =
          ∑ θ : Θ, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
            ∑ f : ↥T → SourceDefectFamily, value j T f θ := by
        have hT (T : Finset (Fin K)) : (∑ f : ↥T → SourceDefectFamily, ∑ θ : Θ, value j T f θ) =
            ∑ θ : Θ, ∑ f : ↥T → SourceDefectFamily, value j T f θ := Finset.sum_comm
        simp only [hT]
        exact Finset.sum_comm
      simp only [h]
      exact Finset.sum_comm

/-- Apply the calibrated original moment after each Bell term has
averaged all private setups that feed the same marked family. -/
theorem nativeSourceMinoritySetupAverage_le {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hd : 0 < d) (hdK : d ≤ modes.length)
    (error : ℝ) (hError : 0 ≤ error) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let α := (8-5*Real.sqrt 2)/2
    let setupMass := (Fintype.card Setup : ℝ)⁻¹
    let pay (q : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d q.keeps.val q.tests.val q.wins.val q.aborted then
      Real.exp (s*q.failures.val) else 0
    ∀ (side : Bool → Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
      (signed : Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ),
    (∀ b θ T f, 0 ≤ side b θ T f) →
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤
      Real.exp ((101/100 : ℝ)*d)+error) →
    (∀ (right : Bool) (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
      side right θ T f ≤
        ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
          nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
            (nativeSourceHistoryInputs_ofAdvice S κ L θ (sourceStoppedCanonicalTape T f) a)) →
    (∀ T f, T.card < d →
      |setupMass * ∑ θ : Setup, signed θ T f| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*T.card) *
        Real.sqrt (setupMass * ∑ θ : Setup, side false θ T f) * Real.sqrt (setupMass * ∑ θ : Setup, side true θ T f)) →
    |setupMass * ∑ θ : Setup, ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed θ T f| ≤
      Real.exp (-(315/100 : ℝ)*d)+error := by
  intro K A Setup s α setupMass pay side signed hSide hMoment hReplay hCross
  let r := (d : ℝ)/(2*K)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 < r := div_pos hD (by positivity)
  have hrOne : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hs : 0 ≤ setupMass := by unfold setupMass; positivity
  let factor (j : ℕ) := r^j*(1-r)^(K-j)/(63 : ℝ)^j
  have hFactor (j : ℕ) : 0 ≤ factor j := by unfold factor; positivity [sub_pos.mpr hrOne]
  let endpoint (b : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := setupMass * ∑ θ : Setup, side b θ T f
  let cross (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := setupMass * ∑ θ : Setup, signed θ T f
  have hEndpoint (b : Bool) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : 0 ≤ endpoint b T f :=
    mul_nonneg hs (Finset.sum_nonneg (fun θ _ => hSide b θ T f))
  let w (b : Bool) (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures T f b)
  have hTotal (b : Bool) : (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, w b j T f * endpoint b T f) ≤ Real.exp ((101/100 : ℝ)*d)+error := by
    rw [sum_sourceMarkedSetup setupMass (w b) (side b)]
    refine le_trans ?_ ((nativeSourceBelowSetupMoment_le (bits := bits) S reference b P C₀ d κ L modes code clip anchor s
      ⟨hr.le,hrOne.le⟩).trans (hMoment b))
    apply mul_le_mul_of_nonneg_left _ hs
    apply Finset.sum_le_sum
    intro θ _
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro T hT
    apply Finset.sum_le_sum
    intro f _
    have hc := (Finset.mem_powersetCard.mp hT).2
    have hl : T.card < d := by rw [hc]; exact Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (hReplay b θ T f hl) (by unfold w; positivity [hFactor j])
  have h := nativeSourceMinority_averagedTerms_le K d hd hdK error hError endpoint cross hEndpoint hTotal hCross
  have he := sum_sourceMarkedSetup (d := d) setupMass (fun _ T f => ∏ i : ↥T, sourceDefectCoefficient (f i)) signed
  exact le_of_eq_of_le (congrArg abs he.symm) h

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
