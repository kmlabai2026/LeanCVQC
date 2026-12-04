import Theorems.Lem_QSampVerif_NativeSourceHistoryExactTickets
import Theorems.Lem_QSampVerif_RSPBasisSampling
import Theorems.Lem_QSampVerif_WeightedSourceMoment

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 4800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped BigOperators Classical

/-- A representative dyadic seed for every exact auxiliary axes choice.
The original sample uses all eight independent five-axis coordinates. -/
noncomputable def sourceDiagnosticRepresentative (bits : ℕ) (axes : Fin 8 → Axis) : Qubits (tagSampleBits bits) :=
  let i : Fin (5^8) := finFunctionFinEquiv axes
  let h : 5^8 ≤ 2^tagSampleBits bits := (by decide : 5^8 ≤ 2^19).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left ..))
  (bitsEquivFin (tagSampleBits bits)).symm (Fin.castLE h i)

theorem sourceDiagnosticRepresentative_sample (bits : ℕ) (axes : Fin 8 → Axis) :
    sampleRSPTagAxes bits (sourceDiagnosticRepresentative bits axes) = axes := by
  let i : Fin (5^8) := finFunctionFinEquiv axes
  let hBits : 5^8 ≤ 2^tagSampleBits bits := (by decide : 5^8 ≤ 2^19).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 19 bits))
  let ticket : Fin (2^tagSampleBits bits) := Fin.castLE hBits i
  have hTicket : residueTicket ticket = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  change finFunctionFinEquiv.symm (residueTicket ((bitsEquivFin (tagSampleBits bits))
    ((bitsEquivFin (tagSampleBits bits)).symm ticket))) = axes
  rw [Equiv.apply_symm_apply,hTicket]
  exact Equiv.symm_apply_apply finFunctionFinEquiv _

/-- Only the decoded auxiliary axes enter the marked diagnosis and the
current first question. Continuation keeps its separate original coins. -/
theorem NativeSourceHistoryInputs.step_diagnostic_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (x : NativeSourceHistoryInputs rounds modes.length bits)
    (diagnostic : Fin rounds → Qubits (tagSampleBits bits))
    (hAxes : ∀ i, sampleRSPTagAxes bits (x.diagnostic i) = sampleRSPTagAxes bits (diagnostic i)) :
    x.step S reference right P C₀ d κ L modes code clip anchor =
      ({x with diagnostic := diagnostic}).step S reference right P C₀ d κ L modes code clip anchor := by
  let y : NativeSourceHistoryInputs rounds modes.length bits := {x with diagnostic := diagnostic}
  funext j report ψ
  by_cases hj : j < rounds
  · let i : Fin rounds := ⟨j,hj⟩
    have hMsg (b : Bool) : x.message S reference C₀ d κ L modes i b = y.message S reference C₀ d κ L modes i b := by
      simp only [NativeSourceHistoryInputs.message,independentMarkedStaticMessage,y,hAxes]
    have hDiag (raw : Str) : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes x.original x.tape
        (x.diagnostic i) reference code raw =
        independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes y.original y.tape
          (y.diagnostic i) reference code raw := by
      simp only [independentMarkedStaticDiagnosisSetting,y,hAxes]
    change x.step S reference right P C₀ d κ L modes code clip anchor j report ψ =
      y.step S reference right P C₀ d κ L modes code clip anchor j report ψ
    simp only [NativeSourceHistoryInputs.step,dif_pos hj]
    let coins := fun k => rspAttemptCoinsAt S κ L bits k x.original
    let first := markedOriginalStep P (2*j)
    let second := markedOriginalStep P (2*j+1)
    let core := nativeSourceLiveCore P.n j
    let raw := (List.ofFn report.1).take clip
    let stage (params : DefectSetting × Str × Str) :=
      nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) params.1
        (markedPolicyRecord right (rspIndexedMarkedPolicy C₀ d modes coins x.tape j) 0) report.2.1.1
        (independentMarkedStaticContinuationSetting C₀ d j modes coins x.tape (x.twirl i) (x.phase i))
        params.2.2 report.2.1.2 (report.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first params.2.1 ψ report.1)
    let args (v : NativeSourceHistoryInputs rounds modes.length bits) : DefectSetting × Str × Str :=
      (independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes v.original v.tape (v.diagnostic i)
        reference code raw,v.message S reference C₀ d κ L modes i false,v.message S reference C₀ d κ L modes i true)
    have hArgs : args x = args y := Prod.ext (hDiag raw) (Prod.ext (hMsg false) (hMsg true))
    change stage (args x) = stage (args y)
    exact congrArg stage hArgs
  · simp only [NativeSourceHistoryInputs.step,dif_neg hj]

noncomputable def sourceDiagnosticRoundedLaw (bits : ℕ) (axes : Fin 8 → Axis) : ℝ :=
  (Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = axes} : ℝ) / (2^tagSampleBits bits : ℕ)

noncomputable def sourceDiagnosticExactLaw (_ : Fin 8 → Axis) : ℝ := (1 : ℝ)/Fintype.card (Fin 8 → Axis)

theorem sourceDiagnosticRoundedLaw_average (bits : ℕ) (f : (Fin 8 → Axis) → ℝ) :
    rspFairAverage (fun u => f (sampleRSPTagAxes bits u)) = ∑ axes, sourceDiagnosticRoundedLaw bits axes * f axes := by
  unfold rspFairAverage
  rw [← Fintype.sum_fiberwise (sampleRSPTagAxes bits) (fun u => f (sampleRSPTagAxes bits u)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro axes _
  have hSum : (∑ u : {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = axes}, f (sampleRSPTagAxes bits u)) =
      (Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = axes} : ℝ)*f axes := by
    calc
      _ = ∑ _ : {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = axes}, f axes :=
        Finset.sum_congr rfl fun j _ => congrArg f j.property
      _ = _ := by simp [nsmul_eq_mul]
  rw [hSum,sourceDiagnosticRoundedLaw]
  push_cast
  ring

/-- Read every auxiliary diagnosis ticket with its original probability,
including all dyadic preimages of each complete axes tuple. -/
theorem sourceDiagnosticProduct_average (rounds bits : ℕ) (F : (Fin rounds → Fin 8 → Axis) → ℝ) :
    (∑ u : Fin rounds → Qubits (tagSampleBits bits),
        (∏ _ : Fin rounds, ((2 : ℝ)^tagSampleBits bits)⁻¹) * F (fun i => sampleRSPTagAxes bits (u i))) =
      ∑ a : Fin rounds → Fin 8 → Axis, (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * F a := by
  let read (u : Fin rounds → Qubits (tagSampleBits bits)) (i : Fin rounds) := sampleRSPTagAxes bits (u i)
  let w : ℝ := ((2 : ℝ)^tagSampleBits bits)⁻¹
  change (∑ u, (∏ _ : Fin rounds, w) * F (read u)) = _
  rw [← Fintype.sum_fiberwise read (fun u => (∏ _ : Fin rounds, w) * F (read u))]
  apply Finset.sum_congr rfl
  intro a _
  let fiber : {u : Fin rounds → Qubits (tagSampleBits bits) // read u = a} ≃
      (∀ i : Fin rounds, {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = a i}) :=
    { toFun := fun u i => ⟨u.val i,congrFun u.property i⟩
      invFun := fun u => ⟨fun i => (u i).val,funext (fun i => (u i).property)⟩
      left_inv := fun u => Subtype.ext rfl
      right_inv := fun u => funext (fun i => Subtype.ext rfl) }
  calc
    _ = ∑ _ : {u : Fin rounds → Qubits (tagSampleBits bits) // read u = a},
        (∏ _ : Fin rounds, w) * F a :=
      Finset.sum_congr rfl (fun u _ => congrArg (fun a => (∏ _ : Fin rounds, w) * F a) u.property)
    _ = (∏ i, sourceDiagnosticRoundedLaw bits (a i)) * F a := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_congr fiber,Fintype.card_pi]
      rw [Nat.cast_prod,← mul_assoc,← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      unfold sourceDiagnosticRoundedLaw w
      rw [div_eq_mul_inv]
      push_cast
      rfl

/-- Replacing the independent auxiliary axes on all original attempts
costs at most one ticket per attempt times the range of the payoff. -/
theorem sourceDiagnosticPayoff_le (rounds bits : ℕ) (B : ℝ)
    (F : (Fin rounds → Fin 8 → Axis) → ℝ) (hF : ∀ axes, F axes ∈ Set.Icc 0 B) :
    (∑ a : Fin rounds → Fin 8 → Axis, (∏ j, sourceDiagnosticExactLaw (a j)) * F a) ≤
      (∑ a : Fin rounds → Fin 8 → Axis, (∏ j, sourceDiagnosticRoundedLaw bits (a j)) * F a) +
        B*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  let p := sourceDiagnosticExactLaw
  let q := sourceDiagnosticRoundedLaw bits
  have hp₀ (a : Fin 8 → Axis) : 0 ≤ p a := by unfold p sourceDiagnosticExactLaw; positivity
  have hq₀ (a : Fin 8 → Axis) : 0 ≤ q a := by unfold q sourceDiagnosticRoundedLaw; positivity
  have hp : ∑ a, p a = 1 := by
    simp only [p,sourceDiagnosticExactLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [one_div]
    exact mul_inv_cancel₀ (by positivity)
  have hq : ∑ a, q a = 1 := by
    simpa using (sourceDiagnosticRoundedLaw_average bits (fun _ => 1)).symm
  let pₙ (a : Fin rounds → Fin 8 → Axis) := ∏ j, p (a j)
  let qₙ (a : Fin rounds → Fin 8 → Axis) := ∏ j, q (a j)
  have hpₙ : ∑ a, pₙ a = 1 := by unfold pₙ; rw [← Fintype.prod_sum]; simp [hp]
  have hqₙ : ∑ a, qₙ a = 1 := by unfold qₙ; rw [← Fintype.prod_sum]; simp [hq]
  have hOne : finiteTvDist p q ≤ ((2 : ℝ)^bits)⁻¹ := by
    unfold finiteTvDist
    simpa only [p,q,sourceDiagnosticExactLaw,sourceDiagnosticRoundedLaw,abs_sub_comm] using sampleRSPTagAxes_tv bits
  have hAll := (FiniteDyadicRounding.finiteTvDist_iid_le p q hp₀ hq₀ hp hq rounds).trans
    (mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg _))
  have hB := (hF (fun _ _ => (0 : Axis))).1.trans (hF (fun _ _ => (0 : Axis))).2
  have h := (finitePayoff_tv_le pₙ qₙ F B hpₙ hqₙ hF).trans (mul_le_mul_of_nonneg_left hAll hB)
  change |(∑ a, pₙ a*F a)-(∑ a, qₙ a*F a)| ≤ _ at h
  have hl := (le_abs_self _).trans h
  change (∑ a, pₙ a*F a) ≤ (∑ a, qₙ a*F a)+B*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹
  linarith only [hl]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
