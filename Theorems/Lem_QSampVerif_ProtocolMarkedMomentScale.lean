import Theorems.Lem_QSampVerif_ProtocolPreparationDecay
import Theorems.Lem_QSampVerif_RSPMarkedMomentCalibration
import Theorems.Lem_QSampVerif_HNNativeConditionalDrift

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel

attribute [local irreducible] protocolScale

/-- The original verifier's source horizon has a linear exponential
bound in the security scale, including the whole ordered retained grid. -/
theorem protocolSourceClock_exp {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam C,
      let μ := protocolScale lam C.encode.length
      let K := (protocolPreparationPublicSetup lam C).modes.length
      let N := protocolPreparationPublicAttempts lam C
      8*μ ≤ K ∧ K ≤ N ∧ (N : ℝ) ≤ Real.exp (A * μ) := by
  obtain ⟨p,hp⟩ := hV.2.2.2.2.2
  let A := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ)*(2+1)
  refine ⟨A,by positivity,?_⟩
  intro lam C μ K N
  let x := commonInput lam C
  have hμ : (1 : ℝ) ≤ μ := by
    exact_mod_cast (show 1 ≤ μ by unfold μ; delta protocolScale; omega)
  have hLen : x.length = 2*(lam+C.encode.length+1) := by
    simp only [x,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hx : (x.length : ℝ) ≤ Real.exp (2*(μ : ℝ)) := by
    rw [hLen,Nat.cast_mul,Nat.cast_ofNat,show 2*(μ : ℝ) = μ+μ by ring,Real.exp_add]
    have hRoot := protocolScale_exp_bound lam C.encode.length
    have hTwo : (2 : ℝ) ≤ Real.exp μ := by linarith only [hμ,Real.add_one_le_exp (μ : ℝ)]
    exact mul_le_mul hTwo (by exact_mod_cast hRoot) (by positivity) (by positivity)
  obtain ⟨hSize,hSquare,hN⟩ := protocol_preparation_counts hFront lam C
  have hK : K = (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side :=
    (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  have hHorizon : N ≤ p.eval x.length := hN.trans
    ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (hp x)))
  refine ⟨hSize,hK.trans_le hSquare,?_⟩
  exact (show (N : ℝ) ≤ ((p.eval x.length : ℕ) : ℝ) by exact_mod_cast hHorizon).trans
    (natPolynomial_eval_le_exp_of_one_le p hμ (by norm_num : (0 : ℝ) ≤ 2) hx)

/-- The exponential failure tilt, the number of rare counter events and
the physical ticket errors together remain on a quadratic scale. -/
theorem markedMoment_errorCoefficient_le (μ K N : ℕ) (A : ℝ)
    (hμ : 1 ≤ μ) (hA : 0 ≤ A) (hK : 8*μ ≤ K) (hKN : K ≤ N) (hN : (N : ℝ) ≤ Real.exp (A*μ)) :
    let d := 8*μ
    let β : ℝ := d / K
    let s := 2 * Real.log (128 * 63 / β)
    let E := 16*(8064+A)+7*(A+1)+125
    Real.exp (s*d) * (2*((N : ℝ)+1)^7+2*N+121*K) ≤ Real.exp (E*(μ : ℝ)^2) := by
  intro d β s E
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hsq : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hμR) hμ0]
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKN' : (K : ℝ) ≤ N := by exact_mod_cast hKN
  have hRatio : 128*63/β ≤ 8064 * Real.exp (A*μ) := by
    change (128*63 : ℝ)/((d : ℝ)/K) ≤ _
    rw [div_div_eq_mul_div]
    norm_num
    calc
      _ ≤ (8064 : ℝ)*K := div_le_self (by positivity) hD
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKN'.trans hN) (by norm_num)
  have hLog : Real.log (128*63/β) ≤ 8064 + A*μ := by
    have hp : 0 < 128*63/β := div_pos (by norm_num) (div_pos (lt_of_lt_of_le zero_lt_one hD) hK0)
    have he := Real.log_le_log hp hRatio
    rw [Real.log_mul (by norm_num : (8064 : ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp] at he
    have hConst := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8064)
    linarith only [he,hConst]
  have hdR : (d : ℝ) = 8*μ := by simp [d]
  have hTilt : s*d ≤ 16*(8064+A)*(μ : ℝ)^2 := by
    change 2*Real.log (128*63/β)*(d : ℝ) ≤ _
    rw [hdR]
    have hM := mul_le_mul_of_nonneg_right hLog hμ0
    nlinarith only [hM,hsq]
  have hNOne : (N : ℝ)+1 ≤ Real.exp ((A+1)*μ) := by
    have hExpOne : (1 : ℝ) ≤ Real.exp (A*μ) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonneg hA hμ0)
    have hExpTwo : (2 : ℝ) ≤ Real.exp μ := by linarith only [hμR,Real.add_one_le_exp (μ : ℝ)]
    calc
      _ ≤ 2 * Real.exp (A*μ) := by linarith
      _ ≤ Real.exp μ * Real.exp (A*μ) := mul_le_mul_of_nonneg_right hExpTwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSeven : (N : ℝ)+1 ≤ ((N : ℝ)+1)^7 := by
    have hN' : (1 : ℝ) ≤ (N : ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
    simpa only [pow_one] using pow_le_pow_right₀ hN' (by decide : 1 ≤ 7)
  have hCount : 2*((N : ℝ)+1)^7+2*N+121*K ≤ 125*((N : ℝ)+1)^7 := by
    linarith only [hKN',hSeven]
  have h125 : (125 : ℝ) ≤ Real.exp (125*(μ : ℝ)^2) := by
    linarith only [hsq,hμR,Real.add_one_le_exp (125*(μ : ℝ)^2)]
  have hPow : ((N : ℝ)+1)^7 ≤ Real.exp (7*(A+1)*(μ : ℝ)^2) := by
    refine (pow_le_pow_left₀ (by positivity) hNOne 7).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ A+1 by positivity)]
  have hBudget := mul_le_mul h125 hPow (by positivity : 0 ≤ ((N : ℝ)+1)^7) (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (16*(8064+A)*(μ : ℝ)^2) *
        (Real.exp (125*(μ : ℝ)^2) * Real.exp (7*(A+1)*(μ : ℝ)^2)) := by
      apply mul_le_mul (Real.exp_le_exp.mpr hTilt) (hCount.trans hBudget) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; unfold E; ring

/-- The common QFHE loss and the cubic coin precision absorb the
weighted error terms of the original marked comparison uniformly in
the target circuit. The comparison error may already include a
quadratic exponential factor from conditioning on a common event. -/
theorem protocolMarkedMoment_residual_eventually {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 ≤ η μ) (hSecure : QFHEPowerSecurity S b η)
    (D J : ℝ) (hD : 0 ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam →
      let μ := protocolScale lam C.encode.length
      let K := (protocolPreparationPublicSetup lam C).modes.length
      let N := protocolPreparationPublicAttempts lam C
      let s := 2 * Real.log (128 * 63 / (((8*μ : ℕ) : ℝ) / K))
      let γ := Real.exp (-((E+1)*(μ : ℝ)^2))
      let ticket := ((2 : ℝ)^protocolCoinPrecision μ)⁻¹
      ∀ comparison : ℝ, 0 ≤ comparison → comparison ≤ D*Real.exp (J*(μ : ℝ)^2)*ticket →
        let ε := physicalDriftSlack (protocolCoinPrecision μ) (η μ) γ +
          (1+canonicalPreparationConstant)*comparison
        Real.exp (s*((8*μ : ℕ) : ℝ)) * (2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤
          (4*(1+2*canonicalPreparationConstant)+2)*Real.exp (-(μ : ℝ)) := by
  obtain ⟨A,hA,hClock⟩ := protocolSourceClock_exp hV hFront
  let E := 16*(8064+A)+7*(A+1)+125
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨tη,hLoss⟩ := hSecure 0 E
  obtain ⟨t₀,hRound⟩ := protocolCoinPrecision_weighted_error E 1 (by norm_num)
  obtain ⟨t₁,hComparison⟩ := protocolCoinPrecision_weighted_error (E+J) D hD
  refine ⟨E,hE,max tη (max t₀ t₁),?_⟩
  intro lam C hLam μ K N s γ ticket comparison hComparison0 hComparisonBound ε
  have hμNat : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hLamμ : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hμ : (1 : ℝ) ≤ μ := by exact_mod_cast hμNat
  have hsq : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hThreshold := hLam.trans hLamμ
  have hηSmall := (hLoss μ ((le_max_left _ _).trans hThreshold)).2.2
  let M := Real.exp (E*(μ : ℝ)^2)
  let err := Real.exp (-(μ : ℝ))
  have hGamma : M*γ ≤ err := by
    unfold M γ err
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [hsq])
  have hTicket : M*ticket ≤ err := by
    have h := hRound μ ((le_max_left _ _).trans ((le_max_right _ _).trans hThreshold))
    simpa only [M,ticket,err,one_mul,div_eq_mul_inv] using h
  have hCompare : M*comparison ≤ err := by
    refine (mul_le_mul_of_nonneg_left hComparisonBound (Real.exp_pos _).le).trans ?_
    have h := hComparison μ ((le_max_right _ _).trans ((le_max_right _ _).trans hThreshold))
    calc
      M*(D*Real.exp (J*(μ : ℝ)^2)*ticket) = D*Real.exp ((E+J)*(μ : ℝ)^2)*ticket := by
        unfold M
        rw [show (E+J)*(μ : ℝ)^2 = E*(μ : ℝ)^2+J*(μ : ℝ)^2 by ring,Real.exp_add]
        ring
      _ ≤ err := by simpa only [ticket,err,div_eq_mul_inv] using h
  let R := 1+2*canonicalPreparationConstant
  have hC : 0 ≤ canonicalPreparationConstant := by unfold canonicalPreparationConstant; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hη0 := hη μ
  have hTick0 : 0 ≤ ticket := by unfold ticket; positivity
  have hGamma0 : 0 ≤ γ := (Real.exp_pos _).le
  have hDen : (1 : ℝ) ≤ 24*Real.sqrt 2 := by
    have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      have hn := Real.sqrt_nonneg (2 : ℝ)
      have he := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      by_contra! hh
      nlinarith only [hn,he,hh,mul_nonneg hn (sub_nonneg.mpr hh.le)]
    linarith
  have hScore := div_le_self hη0 hDen
  have hSlack : ε ≤ R*(η μ+ticket+γ+comparison) := by
    have hScaled := mul_le_mul_of_nonneg_left hScore hC
    have hEtaNonneg := mul_nonneg hC hη0
    have hGammaNonneg := mul_nonneg hC hGamma0
    have hCompNonneg := mul_nonneg hC hComparison0
    change η μ/(24*Real.sqrt 2) + ticket +
      canonicalPreparationConstant*(η μ/(24*Real.sqrt 2)+ticket+ticket+η μ) +
      (1+canonicalPreparationConstant)*γ+(1+canonicalPreparationConstant)*comparison ≤
      (1+2*canonicalPreparationConstant)*(η μ+ticket+γ+comparison)
    nlinarith only [hScore,hScaled,hEtaNonneg,hGammaNonneg,hCompNonneg,hC,hTick0,
      mul_nonneg hC hTick0]
  have hM : 0 ≤ M := (Real.exp_pos _).le
  have hEps : M*ε ≤ R*(4*err) := by
    refine (mul_le_mul_of_nonneg_left hSlack hM).trans ?_
    have hSum : M*(η μ+ticket+γ+comparison) ≤ 4*err := by
      change M*η μ ≤ err at hηSmall
      linarith only [hηSmall,hTicket,hGamma,hCompare]
    calc
      _ = R*(M*(η μ+ticket+γ+comparison)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hR
  obtain ⟨hK,hKN,hN⟩ := hClock lam C
  have hBudget := markedMoment_errorCoefficient_le μ K N A hμNat hA hK hKN hN
  change Real.exp (s*((8*μ : ℕ) : ℝ)) * (2*((N : ℝ)+1)^7+2*N+121*K) ≤ M at hBudget
  let F := Real.exp (s*((8*μ : ℕ) : ℝ))
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hN7 : (0 : ℝ) ≤ ((N : ℝ)+1)^7 := by positivity
  have hRare : F*(2*((N : ℝ)+1)^7)*γ ≤ err :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN0,hK0] : 2*((N : ℝ)+1)^7 ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hGamma0).trans hGamma
  have hEps0 : 0 ≤ ε := by unfold ε physicalDriftSlack physicalScoreSlack; dsimp only; positivity
  have hDrift : F*(2*N)*ε ≤ R*(4*err) :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN7,hK0] : 2*(N : ℝ) ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hEps0).trans hEps
  have hSampling : F*(121*K)*ticket ≤ err :=
    (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hN7,hN0] : 121*(K : ℝ) ≤
      2*((N : ℝ)+1)^7+2*N+121*K) hF) hBudget) hTick0).trans hTicket
  change F*(2*((N : ℝ)+1)^7*γ+2*N*ε+121*K*ticket) ≤ (4*R+2)*err
  nlinarith only [hRare,hDrift,hSampling]

end QSampVerif.HNTest.NativeMeasurement
