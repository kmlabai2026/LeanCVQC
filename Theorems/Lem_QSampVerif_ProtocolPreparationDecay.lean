import Theorems.Lem_QSampVerif_ProtocolPreparationFrontComplete
import Theorems.Lem_QSampVerif_ProtocolCoinError
import Theorems.Lem_QSampVerif_SubexponentialSecurityScale
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

attribute [local irreducible] protocolScale

private theorem protocol_input_length_bound (lam : ℕ) (C : TargetCircuit) :
    ((commonInput lam C).length : ℝ) ≤ Real.exp (2*(protocolScale lam C.encode.length : ℝ)^2) := by
  let μ := protocolScale lam C.encode.length
  have hm : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hmR : (1 : ℝ) ≤ μ := by exact_mod_cast hm
  have hLen : (commonInput lam C).length = 2*(lam+C.encode.length+1) := by
    simp only [commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  rw [hLen]
  push_cast
  have hSize := protocolScale_exp_bound lam C.encode.length
  have hTwo : (2 : ℝ) ≤ Real.exp μ := by linarith [Real.add_one_le_exp (μ : ℝ)]
  calc
    _ ≤ Real.exp μ * Real.exp μ := mul_le_mul hTwo hSize (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmR) (show (0 : ℝ) ≤ μ by positivity)]

/-- The retained grid fits within the number of original source attempts,
which is bounded by the actual preparation clock. -/
theorem protocol_preparation_counts {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    let p := protocolPreparationPublicSetup lam C
    let N := protocolPreparationPublicAttempts lam C
    8*μ ≤ p.modes.length ∧ p.side*p.side ≤ N ∧ N ≤ V.rounds (commonInput lam C) := by
  intro μ p N
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let priv := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hN : N = rspAttemptCount priv.calibration priv.modes.length priv.defect :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hRounds : V.rounds x = 2*rspAttemptCount priv.calibration priv.modes.length priv.defect+1+
      mbqcPlanEdgeRounds plans+((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum :=
    (hFront lam C []).2.2.2.2.2.2.1
  have hValid : p.Valid := protocolPreparationPublicSetup_valid lam C
  have hDefect : p.defect = 8*μ := rfl
  have hCalPos : 1 ≤ p.calibration := hValid.1
  have hDefectPos : 0 < p.defect := hValid.2.1
  have hFit : p.defect ≤ p.modes.length := hValid.2.2.1
  have hArea : p.modes.length = p.side*p.side := hValid.2.2.2.2
  have hQ : rspKeepProbability p.calibration p.modes.length p.defect ≤ 1 := by
    unfold rspKeepProbability
    have hDen := rspCalibrationNumerator_pos p.calibration p.modes.length p.defect hCalPos hDefectPos hFit
    refine (div_le_one (by exact_mod_cast pow_pos hDen 2)).mpr ?_
    exact_mod_cast rspKeepNumerator_le_denominator p.calibration p.modes.length p.defect hCalPos hFit
  have hKeep : (4 : ℝ)*p.modes.length ≤ N * rspKeepProbability p.calibration p.modes.length p.defect :=
    (rspAttemptCount_honest_margins p.calibration p.modes.length p.defect hCalPos hDefectPos hFit).1
  have hMul := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) N)
  have hK : (p.modes.length : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) p.modes.length]
  refine ⟨hDefect ▸ hFit,?_,?_⟩
  · rw [← hArea]
    exact_mod_cast hK
  · change N ≤ V.rounds x
    omega

/-- The actual front's source and graph-preparation error is bounded by
four times the exponential scale once the scheme covers its public size. -/
theorem protocolPreparationError_eventually_le {S : QFHEScheme} {b : ℕ} (η : ℕ → ℝ)
    (hη : ∀ μ, 0 ≤ η μ)
    (hSecurity : ∀ budget loss : ℝ, ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)))
    {V : ClassicalVerifier} {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam →
      let μ := protocolScale lam C.encode.length
      S.CorrectWithin (μ^b) protocolSourceDepth sourceCircuit.size (η μ) ∧
      protocolPreparationError lam C (η μ) ≤ 4*Real.exp (-(μ : ℝ)) := by
  obtain ⟨poly,hPoly⟩ := hV.2.2.2.2.2
  let A : ℝ := ((poly.eval 1 : ℕ) : ℝ) + (poly.natDegree : ℝ)*(2+1)
  let B : ℝ := (sourceCircuit.size : ℝ)+1
  obtain ⟨crypto,hCrypto⟩ := hSecurity B (A+1)
  obtain ⟨rounding,hRounded⟩ := protocolCoinPrecision_weighted_error A 2 (by norm_num)
  refine ⟨max crypto rounding,?_⟩
  intro lam C hLam μ
  let p := protocolPreparationPublicSetup lam C
  let N := protocolPreparationPublicAttempts lam C
  let x := commonInput lam C
  obtain ⟨hDefect,hSide,hN⟩ := protocol_preparation_counts hFront lam C
  have hScale : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hm : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hmR : (1 : ℝ) ≤ μ := by exact_mod_cast hm
  have hSquare : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  obtain ⟨hCorrect,hLoss⟩ := hCrypto μ ((le_max_left _ _).trans (hLam.trans hScale))
  have hSize : (sourceCircuit.size : ℝ) ≤ Real.exp (B*(μ : ℝ)^2) := by
    have hB : (sourceCircuit.size : ℝ) ≤ B*(μ : ℝ)^2 := by
      calc
        _ ≤ B := by dsimp only [B]; linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hSquare
    linarith only [hB,Real.add_one_le_exp (B*(μ : ℝ)^2)]
  refine ⟨fun D hD hDepth hGate => hCorrect protocolSourceDepth D hD hDepth (hGate.trans hSize),?_⟩
  have hPoly' : N ≤ poly.eval x.length := hN.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (hPoly x)))
  have hNExp : (N : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) :=
    (by exact_mod_cast hPoly' : (N : ℝ) ≤ ((poly.eval x.length : ℕ) : ℝ)).trans
      (natPolynomial_eval_le_exp poly hm (by norm_num : (0 : ℝ) ≤ 2) (protocol_input_length_bound lam C))
  have hTwo : (2 : ℝ) ≤ Real.exp ((μ : ℝ)^2) := by linarith [Real.add_one_le_exp ((μ : ℝ)^2)]
  have hBoth : (N : ℝ) + (p.side*p.side : ℕ) ≤ Real.exp ((A+1)*(μ : ℝ)^2) := by
    have hSide' : ((p.side*p.side : ℕ) : ℝ) ≤ N := by exact_mod_cast hSide
    calc
      _ ≤ 2*(N : ℝ) := by linarith
      _ ≤ Real.exp ((μ : ℝ)^2)*Real.exp (A*(μ : ℝ)^2) := mul_le_mul hTwo hNExp (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hCryptoError := (mul_le_mul_of_nonneg_right hBoth (hη μ)).trans hLoss
  have hRound := hRounded μ ((le_max_right _ _).trans (hLam.trans hScale))
  have hRoundError : (N : ℝ)*(2*((2 : ℝ)^protocolCoinPrecision μ)⁻¹) ≤ Real.exp (-(μ : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hNExp (by positivity)).trans ?_
    rw [← mul_assoc,mul_comm (Real.exp (A*(μ : ℝ)^2)) 2,← div_eq_mul_inv]
    exact hRound
  have hDefect' : (8 : ℝ)*μ ≤ p.modes.length := by exact_mod_cast hDefect
  have hTail : Real.exp (-(9*(p.modes.length : ℝ)/8)) ≤ Real.exp (-(μ : ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hDefect',Nat.cast_nonneg (α := ℝ) μ]
  change Real.exp (-((8*μ : ℕ) : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
    N*(η μ+2*((2 : ℝ)^protocolCoinPrecision μ)⁻¹) + (p.side*p.side : ℕ)*η μ ≤ _
  rw [show -((8*μ : ℕ) : ℝ)/8 = -(μ : ℝ) by push_cast; ring, mul_add]
  rw [add_mul] at hCryptoError
  linarith only [hTail,hCryptoError,hRoundError]

/-- The same uniform correctness threshold can require the bounds used
to realize an accepted original history for each canonical copy trace. -/
theorem protocolPreparationError_eventually_with_finish {S : QFHEScheme} {b : ℕ} (η : ℕ → ℝ)
    (hη : ∀ μ, 0 ≤ η μ)
    (hSecurity : ∀ budget loss : ℝ, ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L, S.CorrectWithin (μ^b) L (Real.exp (budget*(μ : ℝ)^2)) (η μ)) ∧
      Real.exp (loss*(μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)))
    {V : ClassicalVerifier} {suffix setup offset config encodeSource : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family) :
    ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam →
      let μ := protocolScale lam C.encode.length
      S.CorrectWithin (μ^b) protocolSourceDepth sourceCircuit.size (η μ) ∧
      η μ < (1/512 : ℝ) ∧
      protocolPreparationError lam C (η μ) ≤
        4*Real.exp (-(μ : ℝ)) ∧ protocolPreparationError lam C (η μ) ≤ 1 := by
  obtain ⟨t₀,hError⟩ := protocolPreparationError_eventually_le η hη hSecurity hV hFront
  obtain ⟨t₁,hCrypto⟩ := hSecurity 0 0
  refine ⟨max (max t₀ t₁) 512,?_⟩
  intro lam C hLam μ
  have hScale : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have ht : max t₀ t₁ ≤ lam := le_trans (le_max_left ..) hLam
  have hg : (512 : ℝ) ≤ μ := by
    exact_mod_cast le_trans (le_trans (le_max_right (max t₀ t₁) 512) hLam) hScale
  have hExp : (512 : ℝ) < Real.exp μ := by linarith [Real.add_one_le_exp (μ : ℝ)]
  have hInv : Real.exp (-(μ : ℝ)) < (1/512 : ℝ) := by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 512)).mpr hExp
  have hηBound : η μ ≤ Real.exp (-(μ : ℝ)) := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using
      (hCrypto μ ((le_max_right t₀ t₁).trans (ht.trans hScale))).2
  obtain ⟨hCorrect,hBound⟩ := hError lam C ((le_max_left t₀ t₁).trans ht)
  exact ⟨hCorrect,hηBound.trans_lt hInv,hBound,hBound.trans (by linarith)⟩

end QSampVerif.HNTest.NativeMeasurement
