import Theorems.Lem_QSampVerif_ProtocolMarkedCompilerScale
import Theorems.Lem_QSampVerif_NativeSourceTapeSubexponential
import Theorems.Lem_QSampVerif_SubexponentialSecurityScale
import Theorems.Lem_QSampVerif_SourceLocalStoppedBudget

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativePacket NativeMeasurement

attribute [local irreducible] protocolScale

/-- The largest native source experiment fits the same eventual IND-CPA
scale for all private setups and for the entire original terminal tape. -/
theorem protocolNativeSourceComparison_scale {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hS : S.Efficient) (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hFrontPPT : front.IsPPT) (hV : V.IsPPT)
    {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecurity : QFHEPowerSecurity S b η)
    (qP qD cost : Polynomial ℕ) :
    ∃ threshold : ℕ, ∀ lam C (base : Str) (P : Prover) (D : QDistinguisher),
      let n := lam+C.encode.length
      let μ := protocolScale lam C.encode.length
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      let after := V.rounds x-(2*N+1)
      threshold ≤ μ → base.length ≤ V.coinLen x → P.size ≤ qP.eval n → D.size ≤ qD.eval n →
      ∃ B key cipher : ℕ,
        p.security+p.depth+p.bits+2*P.size+p.evalCode.length ≤ B ∧
        max (max (max P.size D.size) cap) after ≤ B ∧
        max (max (max p.calibration p.defect) (max K N)) p.side ≤ B ∧
        max (max x.length later.length) (rspAttemptCoinWidth S p.security p.depth p.bits) ≤ B ∧
        key ≤ B ∧ cipher ≤ B ∧
        (∀ (g : Qubits (S.genCoins p.security p.depth)) (e : Qubits (S.encCoins p.security (Question.frameWidth 9))) (q : Str),
          q.length = Question.frameWidth 9 →
          let keys := S.gen p.security p.depth (List.ofFn g)
          keys.2.length ≤ key ∧ (S.enc p.security keys.1 q (List.ofFn e)).length ≤ cipher) ∧
        (∀ A : Prover, A.Valid → A.size ≤ cost.eval B → indcpaAdvantage S p.security p.depth A ≤ η μ) ∧
        sourceCpaSwitchCoefficient K p.defect*(4 : ℝ)^p.defect*η μ ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨grid,_,hClock⟩ := protocolSourceClock_exp hFrontPPT hFront
  obtain ⟨scale,_,hScale⟩ := protocolMarkedCompiler_scale hFrontPPT hFront qP
  obtain ⟨pV,hMachine⟩ := hV.2.2.2.2.2
  obtain ⟨key,cipher,hPackets⟩ := sourcePacketLengths_polynomial hS
  let X := (Polynomial.X : Polynomial ℕ)
  let runtime := pV.comp (2*(X+1))+qD
  obtain ⟨time,hTimeNonneg,hTime⟩ := polynomial_eval_le_exp_protocolScale runtime
  let inputScale := max (scale+1) time
  let fullSize := X+key+cipher
  let fullCost := cost.comp fullSize
  let budget : ℝ := ((fullCost.eval 1 : ℕ) : ℝ)+(fullCost.natDegree : ℝ)*(inputScale+1)
  obtain ⟨threshold,hThreshold⟩ := sourceLocalCpaSwitch_of_power (S := S) (b := b) hη
    (fun cost loss => by
      obtain ⟨threshold,hBound⟩ := hSecurity cost loss
      exact ⟨threshold,fun μ hμ => ⟨(hBound μ hμ).1,(hBound μ hμ).2.2⟩⟩) grid budget
  refine ⟨max 1 threshold,?_⟩
  intro lam C base P D n μ x plans p K N cap later after hμ hBase hP hD
  let R := N*rspAttemptCoinWidth S p.security p.depth p.bits+N+K+P.size+x.length+p.evalCode.length+
    front.msgBound x+p.calibration+p.defect+p.security+p.depth+p.bits
  let input := max (2*R) (runtime.eval n)
  let B := fullSize.eval input
  have hμN : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμN
  have hμSq : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hμLe : (μ : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hR : (R : ℝ) ≤ Real.exp (scale*(μ : ℝ)^2) := (hScale lam C base P hP).2
  have h2R : ((2*R : ℕ) : ℝ) ≤ Real.exp ((scale+1)*(μ : ℝ)^2) := by
    push_cast
    rw [add_mul,one_mul,Real.exp_add,mul_comm (2 : ℝ)]
    exact mul_le_mul hR (by linarith [Real.add_one_le_exp ((μ : ℝ)^2)]) (by positivity) (by positivity)
  have hInput : (input : ℝ) ≤ Real.exp (inputScale*(μ : ℝ)^2) := by
    have hTime' : time*(μ : ℝ) ≤ inputScale*(μ : ℝ)^2 :=
      (mul_le_mul_of_nonneg_left hμLe hTimeNonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [Nat.cast_max]
    exact max_le (h2R.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))))
      ((hTime lam C.encode.length).trans (Real.exp_le_exp.mpr hTime'))
  have hCost : ((cost.eval B : ℕ) : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) := by
    have hEval : cost.eval B = fullCost.eval input := by simp only [B,fullCost,Polynomial.eval_comp]
    rw [hEval]
    exact natPolynomial_eval_le_exp fullCost hμN (hTimeNonneg.trans (le_max_right _ _)) hInput
  have hIn : input ≤ B := by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]
    omega
  have hInR : 2*R ≤ input := le_max_left _ _
  have hNP : p.security+p.depth ≤ input := by dsimp only [R] at hInR; omega
  have hx : x.length = 2*(n+1) := by
    simp only [x,n,commonInput,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,unary,List.length_replicate]
    omega
  have hRun : V.rounds x+V.coinLen x+V.msgBound x+D.size ≤ input := by
    refine (Nat.add_le_add (hMachine x) hD).trans ?_
    have hRuntime : pV.eval x.length + qD.eval n = runtime.eval n := by
      simp only [runtime,X,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_one,hx]
    rw [hRuntime]
    exact le_max_right _ _
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length base
  have hActualSize : K = p.side*p.side :=
    (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hSide : p.side ≤ K := by
    rw [hActualSize]
    by_cases h : p.side = 0
    · exact h.le.trans (Nat.zero_le _)
    · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
  have hCoin : rspAttemptCoinWidth S p.security p.depth p.bits ≤ R := by
    let w := rspAttemptCoinWidth S p.security p.depth p.bits
    have hN : 0 < N := by
      have hN : protocolPreparationPublicAttempts lam C = N :=
        (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
      rw [← hN]
      obtain ⟨hK,hKN,_⟩ := hClock lam C
      omega
    have h := Nat.le_mul_of_pos_left w hN
    dsimp only [R,w] at h ⊢
    omega
  have hLater : later.length ≤ V.coinLen x := by
    simp only [later,List.length_drop]
    exact (Nat.sub_le _ _).trans hBase
  have hAfter : after ≤ V.rounds x := Nat.sub_le _ _
  have hSource : p.security+p.depth+p.bits+2*P.size+p.evalCode.length ≤ B := by
    dsimp only [R] at hInR
    omega
  have hExecutor : max (max (max P.size D.size) cap) after ≤ B := by
    rw [max_le_iff,max_le_iff,max_le_iff]
    dsimp only [R,cap] at hInR ⊢
    omega
  have hPublic : max (max (max p.calibration p.defect) (max K N)) p.side ≤ B := by
    rw [max_le_iff,max_le_iff,max_le_iff,max_le_iff]
    dsimp only [R] at hInR
    omega
  have hTape : max (max x.length later.length) (rspAttemptCoinWidth S p.security p.depth p.bits) ≤ B := by
    rw [max_le_iff,max_le_iff]
    dsimp only [R] at hInR
    omega
  have hKey : key.eval (p.security+p.depth) ≤ B := (evalNat_monotone key hNP).trans (by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]; omega)
  have hCipher : cipher.eval (p.security+p.depth) ≤ B := (evalNat_monotone cipher hNP).trans (by
    simp only [B,fullSize,X,Polynomial.eval_add,Polynomial.eval_X]; omega)
  refine ⟨B,key.eval (p.security+p.depth),cipher.eval (p.security+p.depth),hSource,hExecutor,hPublic,hTape,hKey,hCipher,
    hPackets p.security p.depth,?_⟩
  obtain ⟨hSecure,hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  have hSec : p.security = μ^b := rfl
  have hDefect : p.defect = 8*μ := rfl
  have hSidePublic : (protocolPreparationPublicSetup lam C).side = p.side :=
    (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).1
  have hPublicK : (protocolPreparationPublicSetup lam C).modes.length = K := by
    rw [hActualSize,← hSidePublic]
    exact (protocolPreparationPublicSetup_valid lam C).2.2.2.2
  obtain ⟨hCount,hCountN,hNExp⟩ := hClock lam C
  have hKPos : 1 ≤ K := hPublicK ▸ (show 1 ≤ (protocolPreparationPublicSetup lam C).modes.length by omega)
  have hKExp : (K : ℝ) ≤ Real.exp (grid*(μ : ℝ)) := by
    have hKN : K ≤ protocolPreparationPublicAttempts lam C := hPublicK ▸ hCountN
    exact (show (K : ℝ) ≤ protocolPreparationPublicAttempts lam C by exact_mod_cast hKN).trans hNExp
  refine ⟨?_,?_⟩
  · intro A hA hSize
    rw [hSec]
    exact hSecure p.depth A hA ((show (A.size : ℝ) ≤ ((cost.eval B : ℕ) : ℝ) by exact_mod_cast hSize).trans hCost)
  · rw [hDefect]
    exact hLoss K hKPos hKExp

end QSampVerif.HNTest.NativeLabel
