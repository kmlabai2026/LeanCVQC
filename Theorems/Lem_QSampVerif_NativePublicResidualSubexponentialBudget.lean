import Theorems.Lem_QSampVerif_NativePublicResidualPlacedSuffix
import Theorems.Lem_QSampVerif_SourceSwitchSecurity

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

private theorem regularTagWidth_exact (n : ℕ) : regularTagWidth n = n+117 := by
  have h (p k : ℕ) : NativeFiniteChoice.width p k = p+2*k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [NativeFiniteChoice.width,ih]; omega
  change NativeFiniteChoice.width (n+1) 58 = n+117
  rw [h]

/-- Uniform polynomial cost for a selected original ciphertext challenge,
including the full protected native continuation and measured branches.
No factor proportional to the number of possible reply histories occurs. -/
theorem nativePublicResidualBudget_polynomial : ∃ p : Polynomial ℕ,
    ∀ {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (K C gates M : ℕ),
      nativeTwirlLocalSize first B prep gates ≤ M → K ≤ M → C ≤ M →
      nativePublicResidualAdversaryBudget first B prep anchor K C gates ≤ p.eval M := by
  let X : Polynomial ℕ := Polynomial.X
  let W := (12*X+127)
  let selector : ℕ := 152^58
  let D := 58+Polynomial.C selector*(6*X+3)+3
  let response := (X+1)*(X+1)*(X*1902058)+X*(3+35*(126*(X+1)+92))+X
  let p := 2*W+2*(X+X)+Polynomial.C (3*(1+2*Question.frameWidth 9))+X+response+X+D+X+48936+X
  refine ⟨p,?_⟩
  intro n first B prep anchor K C gates M hLocal hK hC
  unfold nativeTwirlLocalSize at hLocal
  have hn : n ≤ M := by omega
  have hIn : first.inW.length ≤ M := by omega
  have hOut : first.outW.length ≤ M := by omega
  have hFirst : numInstr first.circ ≤ M := by omega
  have hPrep : numInstr prep ≤ M := by omega
  have hB : parityFactorBudget B ≤ M := by omega
  have hGates : gates ≤ M := by omega
  let T := nativePublicRetainedBase first prep
  have hInput : T.first.inW.length = first.inW.length := by
    change ((first.inW.map (regularTagInputWire n)).map _).length = _
    simp only [List.length_map]
  have hWidth : T.dataSize K C ≤ 12*M+127 := by
    change regularTagWidth n+(first.outW.map (regularTagInputWire n)).length+NativePacket.width K C T.first.inW.length ≤ _
    rw [List.length_map,hInput,regularTagWidth_exact]
    simp only [NativePacket.width,NativePacket.inputs,NativeProgramInterpreter.width]
    omega
  have hCompiled : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoader : responseLoadCost T.first.inW ≤ M*(3+35*(126*(M+1)+92)) := by
    refine (responseLoadCost_le T.first.inW).trans ?_
    rw [hInput]
    gcongr
  have hResp : numInstr (responseAny T.first K C) ≤ (M+1)*(M+1)*(M*1902058)+M*(3+35*(126*(M+1)+92))+M := by
    have h := responseAny_numInstr_le T.first K C
    dsimp only at h
    have hTin := hInput.le.trans hIn
    have hTc := hCirc.le.trans hFirst
    apply h.trans
    gcongr
  have hFlag : numInstr (flaggedPauliDilation B anchor) ≤ 58+selector*(6*M+3)+3 := by
    have hc := flaggedPauliDilation_size B anchor
    change _ ≤ 58+selector*(6*parityFactorBudget B+3)+3 at hc
    have hm := Nat.mul_le_mul_left selector (show 6*parityFactorBudget B+3 ≤ 6*M+3 by omega)
    exact hc.trans (Nat.add_le_add_right (Nat.add_le_add_left hm 58) 3)
  unfold nativePublicResidualAdversaryBudget
  change 2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr T.prepare+
    numInstr (responseAny T.first K C)+first.outW.length+numInstr (flaggedPauliDilation B anchor)+parityFactorBudget B+48936+gates ≤ _
  simp only [p,X,W,D,response,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat]
  rw [hCompiled]
  gcongr

/-- Security of the selected physical ciphertext tests, with the given
coefficient of the stopped source expansion at scale `μ` and grid `K`. -/
def NativePublicResidualSecurityWith (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ)
    (coefficient : ℕ → ℕ → ℝ) : Prop :=
      (∀ κ L (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
        q.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ key.eval (κ+L) ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher.eval (κ+L)) ∧
      ∀ (gridScale timeScale : ℝ), 0 ≤ timeScale → ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (gridScale*μ) →
          coefficient μ K * η μ ≤ Real.exp (-(μ : ℝ))) ∧
        ∀ {n d : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
          (L M : ℕ) (G : Layered d)
          (embed : Fin d ↪ Fin ((nativePublicRetainedBase first prep).dataSize (key.eval (μ^b+L)) (cipher.eval (μ^b+L))))
          (out : Fin d) (w : PublicSourceResidualWord) (q r : Question 9),
          μ^b+L ≤ M → (M : ℝ) ≤ Real.exp (timeScale*(μ : ℝ)^2) →
          nativeTwirlLocalSize first B prep (9+numInstr G) ≤ M → q.jointSize ≤ 3 → r.jointSize ≤ 3 →
          let complete := publicResidualCopyLabel first prep (key.eval (μ^b+L)) (cipher.eval (μ^b+L)) ++ Steane.embedCircuit embed G
          indcpaAdvantage S (μ^b) L (nativePublicResidualAdversary first B prep anchor axes
            (key.eval (μ^b+L)) (cipher.eval (μ^b+L)) complete (embed out) w q r) ≤ η μ

abbrev NativePublicResidualSecurity (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ) : Prop :=
  NativePublicResidualSecurityWith S b η key cipher (fun μ K => sourceCpaSwitchCoefficient K (8*μ))

/-- Allow polynomial packet lengths and the physical runtime overhead of
each selected ciphertext test. -/
theorem nativePublicResidualSecurity_of_switch {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} {coefficient : ℕ → ℕ → ℝ}
    (hSecurity : ∀ (B budget : ℝ), ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (B*μ) → coefficient μ K * η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ, NativePublicResidualSecurityWith S b η key cipher coefficient := by
  obtain ⟨key,cipher,hCap⟩ := sourcePacketLengths_polynomial hS
  obtain ⟨p,hP⟩ := nativePublicResidualBudget_polynomial
  let total := p.comp (Polynomial.X+key+cipher)
  refine ⟨key,cipher,hCap,?_⟩
  intro gridScale timeScale hTime
  let scale : ℝ := ((total.eval 1 : ℕ) : ℝ)+(total.natDegree : ℝ)*(timeScale+1)
  obtain ⟨threshold,hSecure⟩ := hSecurity gridScale scale
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ
  obtain ⟨hHide,hLoss⟩ := hSecure μ ((le_max_right _ _).trans hμ)
  refine ⟨hLoss,?_⟩
  intro n d first B prep anchor axes L M G embed out w q r hInput hExp hLocal hq hr complete
  let K := key.eval (μ^b+L)
  let C := cipher.eval (μ^b+L)
  let adv := nativePublicResidualAdversary first B prep anchor axes K C complete (embed out) w q r
  have hSize : numInstr complete ≤ 9+numInstr G := by
    have hPlus {j : ℕ} (u v : Layered j) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
    simp only [complete,hPlus,NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right (publicResidualCopyLabel_size first prep K C) _
  let bound := (Polynomial.X+key+cipher).eval M
  have hBoundEq : bound = M+key.eval M+cipher.eval M := by
    simp only [bound,Polynomial.eval_add,Polynomial.eval_X]
  have hKeyEval : K ≤ key.eval M := evalNat_monotone key hInput
  have hCipherEval : C ≤ cipher.eval M := evalNat_monotone cipher hInput
  have hKey : K ≤ bound := by omega
  have hCipher : C ≤ bound := by omega
  have hPhysical : nativeTwirlLocalSize first B prep (numInstr complete) ≤ bound := by
    unfold nativeTwirlLocalSize at hLocal ⊢
    omega
  have hA := (nativePublicResidualAdversary_size_le first B prep anchor axes K C complete (embed out) w q r hq hr).trans
    (hP first B prep anchor K C (numInstr complete) bound hPhysical hKey hCipher)
  have hTotal : total.eval M = p.eval bound := by simp only [total,bound,Polynomial.eval_comp]
  have hTop := natPolynomial_eval_le_exp total ((le_max_left _ _).trans hμ) hTime hExp
  rw [hTotal] at hTop
  have hs : (adv.size : ℝ) ≤ Real.exp (scale*(μ : ℝ)^2) :=
    (show (adv.size : ℝ) ≤ p.eval bound by exact_mod_cast hA).trans hTop
  exact hHide L adv ((nativePublicRetainedBase first prep).publicCpaProver_valid K C _ _ _) hs

/-- A fixed QFHE security exponent and error bound control the selected
tests after the polynomial packet and runtime overhead. -/
theorem nativePublicResidualSecurity_of_power {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ, NativePublicResidualSecurity S b η key cipher :=
  nativePublicResidualSecurity_of_switch hS (sourceCpaSwitch_of_power hη hSecurity)

/-- The selected physical ciphertext tests and the complete stopped
expansion admit a uniform subexponential security instantiation. -/
theorem nativePublicResidualSecurity_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ) (key cipher : Polynomial ℕ),
      0 < b ∧ (∀ μ, 0 < η μ) ∧ NativePublicResidualSecurity S b η key cipher := by
  obtain ⟨b,η,hb,hη,hA⟩ := hS.powerSecurityWithLoss
  obtain ⟨key,cipher,h⟩ := nativePublicResidualSecurity_of_power hS.1 hη (by
    intro budget loss
    obtain ⟨threshold,hThreshold⟩ := hA budget loss
    exact ⟨threshold,fun μ hμ => ⟨(hThreshold μ hμ).1,(hThreshold μ hμ).2.2⟩⟩)
  exact ⟨b,η,key,cipher,hb,hη,h⟩

end QSampVerif.HNTest.NativeLabel
