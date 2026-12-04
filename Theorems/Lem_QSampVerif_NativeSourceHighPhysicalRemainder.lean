import Theorems.Lem_QSampVerif_NativeSourceHighSetupMoment
import Theorems.Lem_QSampVerif_NativeSourceRemainderScales

set_option autoImplicit false
set_option maxRecDepth 12800
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical BigOperators Matrix MatrixOrder ComplexOrder

private theorem stoppedMarkTerm_stats_cast {K L d : ℕ} (e : K = L) (t : StoppedMarkedTerm K d) (right : Bool) :
    let u := cast (congrArg (fun q => StoppedMarkedTerm q d) e) t
    (∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)) = (∏ i : ↥u.1.val, sourceDefectCoefficient (u.2 i)) ∧
      nativeMarkedFamilyFailures t.1.val t.2 right = nativeMarkedFamilyFailures u.1.val u.2 right := by
  subst L
  exact ⟨rfl,rfl⟩

/-- Bound the signed original high part after averaging the private
setup. Each positive replay is charged to its exact canonical term in
the calibrated original source moment. -/
theorem nativeSourceHighPhysicalRemainder_of_replay {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hd : 0 < d) (hdK : d ≤ modes.length)
    (error : ℝ) (hError : 0 ≤ error)
    (windows : (Fin rounds → RSPAttemptSetupCoins bits) → RSPKeepWindows) :
    let K := modes.length
    let A := NativeSourceMarkedAdvice S κ L
    let Setup := Fin rounds → RSPAttemptSetupCoins bits
    let Θ := {setup : Setup // (windows setup).before.length = K}
    let s := 2*Real.log (128*63/((d : ℝ)/K))
    let r := (d : ℝ)/(2*K)
    let setupMass := (Fintype.card Setup : ℝ)⁻¹
    let B := Real.exp ((101/100 : ℝ)*d)+error
    let pay (q : SourceCounters rounds K d) := if rspMarkedAccepted C₀ K d q.keeps.val q.tests.val q.wins.val q.aborted then
      Real.exp (s*q.failures.val) else 0
    ∀ (keptAnchor : Θ → ℕ → Fin 9) (request : Θ → ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
      (choose : Θ → ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
      (effect : Θ → List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ),
    let paths (θ : Θ) (t : StoppedMarkedTerm (windows θ.val).before.length d) :=
      nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ) (sourceFirstDecoder code)
        (request θ) (choose θ) (zeroState P.n) (zeroState P.n) (nativeStoppedMarkedMode t.1.val t.2)
    (∀ θ h, (effect θ h).PosSemidef) →
    (∀ right : Bool, sourceHistoryExactDiagnosticAverage (original := rounds*rspAttemptCoinWidth S κ L bits) d
      (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay) ≤ B) →
    (∀ (right : Bool) (θ : Θ) (t : StoppedMarkedTerm (windows θ.val).before.length d),
      let u := cast (congrArg (fun q => StoppedMarkedTerm q d) θ.property) t
      nativeSourcePairedSideMass (effect θ) (paths θ t) right ≤
        ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
          nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
            (nativeSourceHistoryInputs_ofAdvice S κ L θ.val (sourceStoppedCanonicalTape u.1.val u.2) a)) →
    |∑ θ : Θ, ∑ t : StoppedMarkedTerm (windows θ.val).before.length d,
      (setupMass * ∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)) *
        nativeSourceHistoryObservable P.n (windows θ.val).before.length (effect θ)
          (nativeSourcePairedDensity P.n (windows θ.val).before.length (paths θ t))| ≤
      Real.exp (-(264/100 : ℝ)*d)+error := by
  intro K A Setup Θ s r setupMass B pay keptAnchor request choose effect paths hEffect hCalibrated hReplay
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
  have hB : 0 ≤ B := by unfold B; positivity
  let markFactor := r^d*(1-r)^(K-d)/(63 : ℝ)^d
  have hFactor : 0 ≤ markFactor := by unfold markFactor; positivity [sub_pos.mpr hrOne]
  let eqTerm (θ : Θ) : StoppedMarkedTerm (windows θ.val).before.length d ≃ StoppedMarkedTerm K d :=
    Equiv.cast (congrArg (fun q => StoppedMarkedTerm q d) θ.property)
  let mass (right : Bool) (θ : Setup) (t : StoppedMarkedTerm K d) :=
    ∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
      nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
        (nativeSourceHistoryInputs_ofAdvice S κ L θ (sourceStoppedCanonicalTape t.1.val t.2) a)
  let W {J : ℕ} (right : Bool) (t : StoppedMarkedTerm J d) :=
    markFactor * |∏ i : ↥t.1.val, sourceDefectCoefficient (t.2 i)| * Real.exp (s*nativeMarkedFamilyFailures t.1.val t.2 right)
  have hW {J : ℕ} (right : Bool) (t : StoppedMarkedTerm J d) : 0 ≤ W right t := by unfold W; positivity
  have hMass (right : Bool) (θ : Setup) (t : StoppedMarkedTerm K d) : 0 ≤ mass right θ t := by
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => by unfold nativeSourceMarkedAdviceWeight nativeSourceCipherWeight sourceDiagnosticExactLaw; positivity)
    · unfold nativeSourceSparseAcceptedMass
      apply Finset.sum_nonneg
      intro h _
      dsimp only
      split <;> first | exact le_rfl | unfold bornWeight; positivity
  have hLocal (right : Bool) (θ : Θ) :
      ∑ t : StoppedMarkedTerm (windows θ.val).before.length d,
        W right t * nativeSourcePairedSideMass (effect θ) (paths θ t) right ≤
      ∑ t : StoppedMarkedTerm K d, W right t * mass right θ.val t := by
    calc
      _ ≤ ∑ t : StoppedMarkedTerm (windows θ.val).before.length d, W right (eqTerm θ t) * mass right θ.val (eqTerm θ t) := by
        apply Finset.sum_le_sum
        intro t _
        have hEq := stoppedMarkTerm_stats_cast θ.property t right
        have hStat : W right t = W right (eqTerm θ t) := by unfold W; rw [hEq.1,hEq.2]; rfl
        rw [← hStat]
        exact mul_le_mul_of_nonneg_left (hReplay right θ t) (hW right t)
      _ = _ := (eqTerm θ).sum_comp (fun t => W right t * mass right θ.val t)
  have hAverage (right : Bool) : setupMass * ∑ θ : Θ, ∑ t : StoppedMarkedTerm (windows θ.val).before.length d,
      W right t * nativeSourcePairedSideMass (effect θ) (paths θ t) right ≤ B := by
    let m (θ : Setup) := ∑ t : StoppedMarkedTerm K d, W right t * mass right θ t
    have hPart : (∑ θ : Θ, m θ.val) ≤ ∑ θ : Setup, m θ := by
      have hSplit := Fintype.sum_subtype_add_sum_subtype (fun θ : Setup => (windows θ).before.length = K) m
      rw [← hSplit]
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun θ _ => Finset.sum_nonneg (fun t _ => mul_nonneg (hW right t) (hMass right θ.val t))
    have hAll : setupMass * (∑ θ : Setup, m θ) ≤ B := by
      have h := nativeSourceStoppedHighSetupMoment_le (bits := bits) S reference right P C₀ d κ L modes code clip anchor s ⟨hr.le,hrOne.le⟩
      have hm (θ : Setup) : m θ = ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard d,
          ∑ f : ↥T → SourceDefectFamily, markFactor * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
            Real.exp (s*nativeMarkedFamilyFailures T f right) *
            (∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
              nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
                (nativeSourceHistoryInputs_ofAdvice S κ L θ (sourceStoppedCanonicalTape T f) a)) :=
        sum_stoppedMarkedTerm (fun T f =>
          markFactor * |∏ i : ↥T, sourceDefectCoefficient (f i)| * Real.exp (s*nativeMarkedFamilyFailures T f right) *
            (∑ a : Fin rounds → A, (∏ i, nativeSourceMarkedAdviceWeight S κ L (a i)) *
              nativeSourceSparseAcceptedMass S reference right P C₀ d κ L modes code clip anchor
                (nativeSourceHistoryInputs_ofAdvice S κ L θ (sourceStoppedCanonicalTape T f) a)))
      simp_rw [hm]
      exact h.trans (hCalibrated right)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hLocal right θ) hSet).trans
      ((mul_le_mul_of_nonneg_left hPart hSet).trans hAll)
  have hHigh := nativeSourceStoppedMarked_average_observable_bound (Θ := Θ) P S κ L K d (fun θ => windows θ.val)
    keptAnchor (fun _ => sourceFirstDecoder code) request choose (zeroState P.n) effect hEffect (fun _ => setupMass)
    (fun _ => hSet) r s B hr hrOne hs hB
  have hNeeded (right : Bool) :
      (∑ θ : Θ, ∑ A ∈ (Finset.univ : Finset (Fin (windows θ.val).before.length)).powersetCard d,
        ∑ family : ↥A → SourceDefectFamily, markFactor * (setupMass * |∏ i : ↥A, sourceDefectCoefficient (family i)|) *
          Real.exp (s*nativeMarkedFamilyFailures A family right) *
            nativeSourcePairedSideMass (effect θ) (nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ)
              (sourceFirstDecoder code) (request θ) (choose θ) (zeroState P.n) (zeroState P.n) (nativeStoppedMarkedMode A family)) right) ≤ B := by
    have he := hAverage right
    rw [Finset.mul_sum] at he
    refine le_of_eq_of_le ?_ he
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.mul_sum]
    let scalar (t : StoppedMarkedTerm (windows θ.val).before.length d) := W right t * nativeSourcePairedSideMass (effect θ) (paths θ t) right
    change _ = ∑ t : StoppedMarkedTerm (windows θ.val).before.length d, setupMass * scalar t
    rw [show (∑ t : StoppedMarkedTerm (windows θ.val).before.length d, setupMass * scalar t) = _ from
      sum_stoppedMarkedTerm (fun A family => setupMass *
        (markFactor * |∏ i : ↥A, sourceDefectCoefficient (family i)| * Real.exp (s*nativeMarkedFamilyFailures A family right) *
          nativeSourcePairedSideMass (effect θ) (nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ)
            (sourceFirstDecoder code) (request θ) (choose θ) (zeroState P.n) (zeroState P.n) (nativeStoppedMarkedMode A family)) right))]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun family _ => by ring
  refine le_trans ?_ (nativeStoppedHigh_moment_le K d hd hdK error hError)
  have h := hHigh hNeeded
  refine le_of_eq_of_le ?_ h
  apply congrArg abs
  apply Finset.sum_congr rfl
  intro θ _
  exact sum_stoppedMarkedTerm (fun A f =>
    (setupMass * ∏ i : ↥A, sourceDefectCoefficient (f i)) *
      nativeSourceHistoryObservable P.n (windows θ.val).before.length (effect θ)
        (nativeSourcePairedDensity P.n (windows θ.val).before.length
          (nativeSourceMarkedPairWindows P S κ L (windows θ.val) (keptAnchor θ) (sourceFirstDecoder code)
            (request θ) (choose θ) (zeroState P.n) (zeroState P.n) (nativeStoppedMarkedMode A f))))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
