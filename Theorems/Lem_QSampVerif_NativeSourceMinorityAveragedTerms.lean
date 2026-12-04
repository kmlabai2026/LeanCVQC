import Theorems.Lem_QSampVerif_NativeSourceMinorityCountBound

set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel

open scoped Classical BigOperators

/-- The Bell comparison may average the actual private settings of
each marked term before taking the two positive square roots. All
lower mark counts still share the two aggregate moments. -/
theorem nativeSourceMinority_averagedTerms_le (K d : ℕ) (hd : 0 < d) (hdK : d ≤ K)
    (error : ℝ) (hError : 0 ≤ error)
    (side : Bool → (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
    (signed : (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
    (hSide : ∀ b T f, 0 ≤ side b T f) :
    let r := (d : ℝ)/(2*K)
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let α := (8-5*Real.sqrt 2)/2
    let factor (j : ℕ) := r^j*(1-r)^(K-j)/(63 : ℝ)^j
    (∀ b, (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily,
        factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
          Real.exp (s*nativeMarkedFamilyFailures T f b) * side b T f) ≤ Real.exp ((101/100 : ℝ)*d)+error) →
    (∀ T f, T.card < d →
      |signed T f| ≤ (24/25 : ℝ)^(α*(256*(d : ℝ))-8*T.card) *
        Real.sqrt (side false T f) * Real.sqrt (side true T f)) →
    |∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily, (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed T f| ≤
      Real.exp (-(315/100 : ℝ)*d)+error := by
  intro r s α factor hTotal hCross
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hK : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hDK : (d : ℝ) ≤ K := by exact_mod_cast hdK
  have hr : 0 < r := div_pos hD (by positivity)
  have hrOne : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hs : 0 ≤ s := by
    unfold s
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ (div_pos hD hK)).2
    have hUnit : (d : ℝ)/K ≤ 1 := (div_le_one hK).2 hDK
    linarith
  have hFactor (j : ℕ) : 0 < factor j := by unfold factor; positivity [sub_pos.mpr hrOne]
  let loss (j : ℕ) := (24/25 : ℝ)^(α*(256*(d : ℝ))-8*j)
  have hLoss (j : ℕ) : 0 < loss j := Real.rpow_pos_of_pos (by norm_num) _
  let coeff {j : ℕ} (t : StoppedMarkedTerm K j) := ∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)
  let p (b : Bool) {j : ℕ} (t : StoppedMarkedTerm K j) := side b t.1.val t.2
  let fail (b : Bool) {j : ℕ} (t : StoppedMarkedTerm K j) : ℝ := nativeMarkedFamilyFailures t.1.val t.2 b
  let M (b : Bool) (j : ℕ) := ∑ t : StoppedMarkedTerm K j, factor j * |coeff t| * Real.exp (s*fail b t) * p b t
  let v (j : ℕ) := ∑ t : StoppedMarkedTerm K j, coeff t * signed t.1.val t.2
  have hM (b : Bool) (j : ℕ) : 0 ≤ M b j :=
    Finset.sum_nonneg (fun t _ => by positivity [hFactor j,hSide b t.1.val t.2])
  have hM_eq (b : Bool) (j : ℕ) : M b j =
      ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures T f b) * side b T f :=
    sum_stoppedMarkedTerm (fun T f =>
      factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures T f b) * side b T f)
  have hv_eq (j : ℕ) : v j = ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed T f :=
    sum_stoppedMarkedTerm (fun T f => (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed T f)
  have hAll (b : Bool) : (∑ j ∈ Finset.range d, M b j) ≤ Real.exp ((101/100 : ℝ)*d)+error := by
    simp only [hM_eq]
    exact hTotal b
  have hCount (j : ℕ) (hj : j < d) : |v j| ≤ loss j *
      (Real.exp (-s*j/2)/factor j) * Real.sqrt (M false j) * Real.sqrt (M true j) := by
    let z (t : StoppedMarkedTerm K j) := signed t.1.val t.2 / loss j
    have hz (t : StoppedMarkedTerm K j) (_ : t ∈ (Finset.univ : Finset (StoppedMarkedTerm K j))) :
        ‖z t‖ ≤ Real.sqrt (p false t * p true t) := by
      have hc := (Finset.mem_powersetCard.mp t.1.property).2
      have ht : t.1.val.card < d := by rw [hc]; exact hj
      have h := hCross t.1.val t.2 ht
      rw [hc] at h
      rw [Real.norm_eq_abs,show z t = signed t.1.val t.2 / loss j from rfl,
        abs_div,abs_of_pos (hLoss j),div_le_iff₀ (hLoss j),Real.sqrt_mul (hSide false t.1.val t.2)]
      exact h.trans_eq (by change loss j * Real.sqrt (p false t) * Real.sqrt (p true t) = _; ring)
    have hf (t : StoppedMarkedTerm K j) (_ : t ∈ (Finset.univ : Finset (StoppedMarkedTerm K j))) :
        (j : ℝ) ≤ fail false t+fail true t := by
      have h := nativeMarkedFamilyFailures_cover t.1.val t.2
      rw [(Finset.mem_powersetCard.mp t.1.property).2] at h
      dsimp only [fail]
      exact_mod_cast h
    have h := stopped_defect_bound_of_physical_sides_geometric (Finset.univ : Finset (StoppedMarkedTerm K j)) coeff z
      (p false) (p true) (fail false) (fail true) j s (factor j) (M false j) (M true j)
      hs (hFactor j) (hM false j) (hM true j) (fun t => hSide false t.1.val t.2)
      (fun t => hSide true t.1.val t.2) hz hf le_rfl le_rfl
    have hv : v j = loss j * ∑ t : StoppedMarkedTerm K j, coeff t • z t := by
      unfold v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      change coeff t * signed t.1.val t.2 = loss j * (coeff t * (signed t.1.val t.2 / loss j))
      field_simp [(hLoss j).ne']
    rw [hv,abs_mul,abs_of_pos (hLoss j)]
    simpa only [Real.norm_eq_abs,mul_assoc] using mul_le_mul_of_nonneg_left h (hLoss j).le
  simpa only [hv_eq] using nativeSourceMinority_countSum_le K d hd hdK error hError M hM hAll v hCount

end QSampVerif.HNTest.NativeLabel
