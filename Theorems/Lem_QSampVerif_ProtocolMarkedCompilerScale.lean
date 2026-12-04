import Theorems.Lem_QSampVerif_ProtocolMarkedMomentScale
import Theorems.Lem_QSampVerif_NativeSourceScheduledClipping

set_option autoImplicit false
set_option maxRecDepth 8800
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel

attribute [local irreducible] protocolScale

/-- Every input to the compiled source-moment experiment is bounded
uniformly by the original verifier's clock and the submitted prover bound. -/
theorem protocolMarkedCompiler_scale {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hV : V.IsPPT) (hFront : ProtocolPreparationFrontSpec S b suffix V setup offset config encodeSource family)
    (q : Polynomial ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam C tape (P : Prover), P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length tape
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let R := N*rspAttemptCoinWidth S p.security p.depth p.bits + N+K+P.size+x.length+p.evalCode.length+
        V.msgBound x+p.calibration+p.defect+p.security+p.depth+p.bits
      (N : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) ∧ (R : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := by
  obtain ⟨pV,hVP⟩ := hV.2.2.2.2.2
  obtain ⟨_,_,hClock⟩ := protocolSourceClock_exp hV hFront
  let X := (Polynomial.X : Polynomial ℕ)
  let U := X+3
  let pBound := pV.comp (2*(X+1))+q+2*(X+1)+Polynomial.C sourceCircuit.code.length+
    9*U+U^b+Polynomial.C protocolSourceDepth+(U^3+1)
  obtain ⟨A,hA,hExp⟩ := polynomial_eval_le_exp_protocolScale pBound
  refine ⟨A,hA,?_⟩
  intro lam C tape P hP μ x plans p K N R
  let n := lam+C.encode.length
  have hμ₁ : 1 ≤ μ := by unfold μ; delta protocolScale; omega
  have hμ₂ : μ ≤ n+3 := by
    have hg : C.encode.length+2 ≤ 2^(C.encode.length+2) := (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hLog := Nat.clog_le_of_le_pow hg
    unfold μ n
    delta protocolScale
    omega
  have hx : x.length = 2*(n+1) := by
    simp only [x,n,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hN : N = protocolPreparationPublicAttempts lam C :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2.symm
  have hSide : (protocolPreparationPublicSetup lam C).side = p.side :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  have hActualSize : K = p.side*p.side :=
    (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hPublicSize : (protocolPreparationPublicSetup lam C).modes.length =
      (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side :=
    (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  have hSize : K = (protocolPreparationPublicSetup lam C).modes.length := by
    rw [hActualSize,hPublicSize,hSide]
  have hKN : K ≤ N := by rw [hSize,hN]; exact (hClock lam C).2.1
  have hFrontAt := hFront lam C tape
  have hCode : p.evalCode = sourceCircuit.code := congrArg (·.code) hFrontAt.1
  have hRounds : 2*N ≤ V.rounds x := by
    have h := hFrontAt.2.2.2.2.2.2.1
    change V.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at h
    omega
  have hCoins : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ V.coinLen x := by
    have h := hFrontAt.2.2.2.2.2.2.2.1
    change V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum at h
    rw [h,rspFrontPreparationOffset]
    change N*rspAttemptCoinWidth S p.security p.depth p.bits ≤
      N*rspAttemptCoinWidth S p.security p.depth p.bits + 4*mbqcPlanVertices plans+mbqcPlanVertices plans+
        (protocolPreparationCoinWidths lam C).sum
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hCombined : N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+V.msgBound x ≤ pV.eval x.length := by
    have h := hVP x
    omega
  have hPow : μ^b ≤ (n+3)^b := Nat.pow_le_pow_left hμ₂ _
  have hBits : μ^3+1 ≤ (n+3)^3+1 := Nat.add_le_add_right (Nat.pow_le_pow_left hμ₂ _) _
  have hPN : P.size ≤ q.eval n := hP
  have hR : R ≤ pBound.eval n := by
    simp only [pBound,U,X,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_ofNat,← hx]
    change N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+P.size+x.length+p.evalCode.length+
      V.msgBound x+μ+8*μ+μ^b+protocolSourceDepth+(μ^3+1) ≤ _
    rw [hCode]
    omega
  have hUpper : ((pBound.eval n : ℕ) : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) := by
    have hU : (1 : ℝ) ≤ μ := by exact_mod_cast hμ₁
    have hSquare : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
    exact (hExp lam C.encode.length).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSquare hA))
  have hRad : (R : ℝ) ≤ Real.exp (A*(μ : ℝ)^2) :=
    (by exact_mod_cast hR : (R : ℝ) ≤ (pBound.eval n : ℕ)).trans hUpper
  have hNR : N ≤ R := by unfold R; omega
  exact ⟨(by exact_mod_cast hNR : (N : ℝ) ≤ R).trans hRad,hRad⟩

end QSampVerif.HNTest.NativeMeasurement
