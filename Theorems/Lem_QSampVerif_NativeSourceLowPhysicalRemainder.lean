import Theorems.Lem_QSampVerif_NativeSourceLowSetupMoment
import Theorems.Lem_QSampVerif_NativeSourceMinorityCountBound

set_option autoImplicit false
set_option maxRecDepth 11900
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix

/-- The many-minority contribution uses both positive original replay
masses. The private setups and all disjoint low counts share the same
calibrated source moment. -/
theorem nativeSourceLowPhysicalRemainder_of_replay {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hd : 0 < d) (hdK : d ≤ modes.length)
    (error : ℝ) (hError : 0 ≤ error) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let r := (d : ℝ)/(2*K)
    let α := (8-5*Real.sqrt 2)/2
    let setupMass := (Fintype.card Setup : ℝ)⁻¹
    let B := Real.exp ((101/100 : ℝ)*d)+error
    let pay (q : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d q.keeps.val q.tests.val q.wins.val q.aborted then
      Real.exp (s*q.failures.val) else 0
    ∀ (side : Bool → Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
      (signed : Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ),
    (∀ b θ T f, 0 ≤ side b θ T f) →
    (∀ θ T f, T.card < d →
      |signed θ T f| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*T.card) *
        Real.sqrt (side false θ T f) * Real.sqrt (side true θ T f)) →
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤ B) →
    (∀ (right : Bool) (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
      side right θ T f ≤
        ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
          nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
            (nativeSourceHistoryInputs_ofAdvice S κ L θ (sourceStoppedCanonicalTape T f) a)) →
    |∑ θ : Setup, ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (setupMass * ∏ i : ↥T, sourceDefectCoefficient (f i)) * signed θ T f| ≤
      Real.exp (-(315/100 : ℝ)*d)+error := by
  intro K A Setup s r α setupMass B pay side signed hSide hCross hCalibrated hReplay
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hSet : 0 ≤ setupMass := by unfold setupMass; positivity
  have hr : 0 < r := div_pos hD (by positivity)
  have hrOne : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hs : 0 ≤ s := by
    unfold s
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ (div_pos hD hK)).2
    have hUnit : (d : ℝ)/K ≤ 1 := (div_le_one hK).2 hDK
    linarith
  let factor (j : ℕ) := r^j*(1-r)^(K-j)/(63 : ℝ)^j
  have hFactor (j : ℕ) : 0 < factor j := by unfold factor; positivity [sub_pos.mpr hrOne]
  let loss (j : ℕ) := (24/25 : ℝ)^(α*(256*(d : ℝ))-8*j)
  have hLoss (j : ℕ) : 0 < loss j := Real.rpow_pos_of_pos (by norm_num) _
  let Tm (j : ℕ) := Setup × StoppedMarkedTerm K j
  let coeff {j : ℕ} (t : Tm j) := setupMass * ∏ i : ↥t.2.1.val, sourceDefectCoefficient (t.2.2 i)
  let p (b : Bool) {j : ℕ} (t : Tm j) := side b t.1 t.2.1.val t.2.2
  let fail (b : Bool) {j : ℕ} (t : Tm j) : ℝ := nativeMarkedFamilyFailures t.2.1.val t.2.2 b
  let m (b : Bool) (j : ℕ) := ∑ t : Tm j, factor j * |coeff t| * Real.exp (s*fail b t) * p b t
  let v (j : ℕ) := ∑ t : Tm j, coeff t * signed t.1 t.2.1.val t.2.2
  have hM (b : Bool) (j : ℕ) : 0 ≤ m b j :=
    Finset.sum_nonneg (fun t _ => by positivity [hFactor j, hSide b t.1 t.2.1.val t.2.2])
  have hReindex (j : ℕ) (g : Setup → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ) :
      (∑ t : Tm j, g t.1 t.2.1.val t.2.2) =
        ∑ θ : Setup, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily, g θ T f := by
    rw [Fintype.sum_prod_type (fun t : Tm j => g t.1 t.2.1.val t.2.2)]
    exact Finset.sum_congr rfl (fun θ _ => sum_stoppedMarkedTerm (g θ))
  have hTotal (b : Bool) : (∑ j ∈ Finset.range d, m b j) ≤ B := by
    refine le_trans ?_ ((nativeSourceBelowSetupMoment_le (bits := bits) S reference b P C₀ d κ L modes code clip anchor
      s ⟨hr.le,hrOne.le⟩).trans (hCalibrated b))
    let G (j : ℕ) (θ : Setup) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
      factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures T f b)
    have he (j : ℕ) : m b j = ∑ θ : Setup, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, setupMass * (G j θ T f * side b θ T f) := by
      unfold m
      refine (hReindex j (fun θ T f => factor j * |setupMass * ∏ i : ↥T, sourceDefectCoefficient (f i)| *
        Real.exp (s*nativeMarkedFamilyFailures T f b) * side b θ T f)).trans ?_
      apply Finset.sum_congr rfl
      intro θ _
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro f _
      rw [abs_mul,abs_of_nonneg hSet]
      unfold G
      ring
    simp_rw [he,← Finset.mul_sum]
    have hOrder : (∑ j ∈ Finset.range d, ∑ θ : Setup,
        ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
          G j θ T f * side b θ T f) =
        ∑ θ : Setup, ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          ∑ f : ↥T → SourceDefectFamily, G j θ T f * side b θ T f := Finset.sum_comm
    rw [hOrder]
    apply mul_le_mul_of_nonneg_left _ hSet
    apply Finset.sum_le_sum
    intro θ _
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro T hT
    apply Finset.sum_le_sum
    intro f _
    have hCard := (Finset.mem_powersetCard.mp hT).2
    have hLess : T.card < d := hCard ▸ Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (hReplay b θ T f hLess) (by unfold G; positivity [hFactor j])
  have hCount (j : ℕ) (hj : j < d) : |v j| ≤ loss j *
      (Real.exp (-s*j/2)/factor j) * Real.sqrt (m false j) * Real.sqrt (m true j) := by
    let z (t : Tm j) := signed t.1 t.2.1.val t.2.2 / loss j
    have hz (t : Tm j) (_ : t ∈ (Finset.univ : Finset (Tm j))) : ‖z t‖ ≤ Real.sqrt (p false t * p true t) := by
      have hc := (Finset.mem_powersetCard.mp t.2.1.property).2
      have ht : t.2.1.val.card < d := by rw [hc]; exact hj
      have h := hCross t.1 t.2.1.val t.2.2 ht
      rw [hc] at h
      rw [Real.norm_eq_abs,show z t = signed t.1 t.2.1.val t.2.2 / loss j from rfl,
        abs_div,abs_of_pos (hLoss j),div_le_iff₀ (hLoss j),Real.sqrt_mul (hSide false t.1 t.2.1.val t.2.2)]
      exact h.trans_eq (by change loss j * Real.sqrt (p false t) * Real.sqrt (p true t) = _; ring)
    have hf (t : Tm j) (_ : t ∈ (Finset.univ : Finset (Tm j))) : (j : ℝ) ≤ fail false t+fail true t := by
      have h := nativeMarkedFamilyFailures_cover t.2.1.val t.2.2
      rw [(Finset.mem_powersetCard.mp t.2.1.property).2] at h
      dsimp only [fail]
      exact_mod_cast h
    have h := stopped_defect_bound_of_physical_sides_geometric (Finset.univ : Finset (Tm j)) coeff z
      (p false) (p true) (fail false) (fail true) j s (factor j) (m false j) (m true j)
      hs (hFactor j) (hM false j) (hM true j) (fun t => hSide false t.1 t.2.1.val t.2.2)
      (fun t => hSide true t.1 t.2.1.val t.2.2) hz hf le_rfl le_rfl
    have hv : v j = loss j * ∑ t : Tm j, coeff t • z t := by
      unfold v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      change coeff t * signed t.1 t.2.1.val t.2.2 = loss j * (coeff t * (signed t.1 t.2.1.val t.2.2 / loss j))
      field_simp [(hLoss j).ne']
    rw [hv,abs_mul,abs_of_pos (hLoss j)]
    simpa only [Real.norm_eq_abs,mul_assoc] using mul_le_mul_of_nonneg_left h (hLoss j).le
  refine le_of_eq_of_le ?_ (nativeSourceMinority_countSum_le K d hd hdK error hError m hM hTotal v hCount)
  apply congrArg abs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => (hReindex j (fun θ T f =>
    (setupMass * ∏ i : ↥T, sourceDefectCoefficient (f i)) * signed θ T f)).symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
