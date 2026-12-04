import Theorems.Lem_QSampVerif_NativeSourceTapeSecurity
import Theorems.Lem_QSampVerif_NativePublicResidualSubexponentialBudget
import Theorems.Lem_QSampVerif_NativeSourceLocalPhaseBudget

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- The selected comparison has polynomial overhead on the full live
chart. The cost uses the original input and output multiplicities,
the protected tape width, and the supplied chronological gate count. -/
theorem nativePlacedSourceBudget_polynomial : ∃ p : Polynomial ℕ,
    ∀ {n m : ℕ} (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
      (sink : Fin m) (K C gates M : ℕ),
      m+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+gates ≤ M →
      K ≤ M → C ≤ M →
      let T := nativePublicSourceBase first prep core sink
      2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+gates+
        first.outW.length+numInstr (responseAny T.first K C)+1 ≤ p.eval M := by
  let X : Polynomial ℕ := Polynomial.X
  let response := (X+1)*(X+1)*(X*1902058)+X*(3+35*(126*(X+1)+92))+X
  let p := 2*(12*X+10)+2*(X+X)+Polynomial.C (3*(1+2*Question.frameWidth 9))+X+X+X+response+1
  refine ⟨p,?_⟩
  intro n m first prep core sink K C gates M hInput hK hC T
  have hIn : first.inW.length ≤ M := by omega
  have hOut : first.outW.length ≤ M := by omega
  have hFirst : numInstr first.circ ≤ M := by omega
  have hPrep : numInstr prep ≤ M := by omega
  have hGates : gates ≤ M := by omega
  have hLength : T.first.inW.length = first.inW.length := by
    change ((first.inW.map core).map _).length = _
    simp only [List.length_map]
  have hWidth : T.dataSize K C ≤ 12*M+10 := by
    change m+(first.outW.map core).length+NativePacket.width K C T.first.inW.length ≤ _
    rw [List.length_map,hLength]
    simp only [NativePacket.width,NativePacket.inputs,NativeProgramInterpreter.width]
    omega
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoader : responseLoadCost T.first.inW ≤ M*(3+35*(126*(M+1)+92)) := by
    refine (responseLoadCost_le T.first.inW).trans ?_
    rw [hLength]
    gcongr
  have hResp : numInstr (responseAny T.first K C) ≤ (M+1)*(M+1)*(M*1902058)+M*(3+35*(126*(M+1)+92))+M := by
    have h := responseAny_numInstr_le T.first K C
    dsimp only at h
    have hTin := hLength.le.trans hIn
    have hTc := hCirc.le.trans hFirst
    exact h.trans (by gcongr)
  simp only [p,X,response,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_ofNat]
  gcongr

/-- At the paper's stopped cutoff the same security exponent absorbs
both the complete physical challenge overhead and the phase expansion
loss. The continuation can occupy any supplied full-chart placement. -/
theorem nativePlacedSourceSecurity_of_power {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ)
    (hSecurity : ∀ (budget loss : ℝ), ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      (∀ L A, Prover.Valid A → (Prover.size A : ℝ) ≤ Real.exp (budget*(μ : ℝ)^2) →
        indcpaAdvantage S (μ^b) L A ≤ η μ) ∧
      Real.exp (loss*(μ : ℝ)^2)*η μ ≤ Real.exp (-(μ : ℝ))) :
    ∃ key cipher : Polynomial ℕ,
      (∀ κ L (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
        q.length = Question.frameWidth 9 →
        let keys := S.gen κ L (List.ofFn g)
        keys.2.length ≤ key.eval (κ+L) ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher.eval (κ+L)) ∧
      ∀ (gridScale timeScale : ℝ), 0 ≤ timeScale → ∃ μ₀ : ℕ, ∀ μ ≥ μ₀,
        (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Real.exp (gridScale*μ) →
          sourceCpaSwitchCoefficient K (8*μ)*(4 : ℝ)^(8*μ)*η μ ≤ Real.exp (-(μ : ℝ))) ∧
        ∀ {n m : ℕ} (L M : ℕ) (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
          (axes : SourceAxisRequest) (reference : Question 9) (_hRef : reference.jointSize ≤ 3),
          let K := key.eval (μ^b+L)
          let C := cipher.eval (μ^b+L)
          let T := nativePublicSourceBase first prep core sink
          ∀ (body : PublicSourceResidualWord → Layered (T.dataSize K C)) (answer : Fin (T.dataSize K C)),
          μ^b+L ≤ M → (M : ℝ) ≤ Real.exp (timeScale*(μ : ℝ)^2) →
          (∀ w, m+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+numInstr (body w) ≤ M) →
          (∀ word l, l ∈ body word → ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
            ∀ r : Fin (first.outW.map core).length,
              coreWire (m+(first.outW.map core).length) (T.packetSize K C)
                (packetWire m (first.outW.map core).length r) ≠ j) →
          |publicSourceResidualScore (nativePlacedSourceWordValue S (μ^b) L K C first prep core sink body answer)
            axes reference| ≤ 20*η μ := by
  obtain ⟨key,cipher,hCap⟩ := sourcePacketLengths_polynomial hS
  obtain ⟨p,hP⟩ := nativePlacedSourceBudget_polynomial
  let total := p.comp (Polynomial.X+key+cipher)
  refine ⟨key,cipher,hCap,?_⟩
  intro gridScale timeScale hTime
  let budget : ℝ := ((total.eval 1 : ℕ) : ℝ)+(total.natDegree : ℝ)*(timeScale+1)
  obtain ⟨threshold,hThreshold⟩ := sourceLocalCpaSwitch_of_power hη hSecurity gridScale budget
  refine ⟨max 1 threshold,?_⟩
  intro μ hμ
  obtain ⟨hSecure,hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨hLoss,?_⟩
  intro n m L M first prep core sink axes reference hRef K C T body answer hLevel hExp hLocal hProtected
  apply nativePlacedSourceResidual_abs_le S (μ^b) L K C first prep core sink body answer axes reference hRef
    (Real.exp (budget*(μ : ℝ)^2)) (η μ) (hCap (μ^b) L) _ (hSecure L) hProtected
  intro word
  let bound := (Polynomial.X+key+cipher).eval M
  have hBound : bound = M+key.eval M+cipher.eval M := by simp only [bound,Polynomial.eval_add,Polynomial.eval_X]
  have hKey := show K ≤ key.eval M from evalNat_monotone key hLevel
  have hCipher := show C ≤ cipher.eval M from evalNat_monotone cipher hLevel
  have hM : M ≤ bound := by omega
  have hSize := hP first prep core sink K C (numInstr (body word)) bound
    ((hLocal word).trans hM) (by omega) (by omega)
  have hTotal : total.eval M = p.eval bound := by simp only [total,bound,Polynomial.eval_comp]
  have hTop := natPolynomial_eval_le_exp total ((le_max_left _ _).trans hμ) hTime hExp
  rw [hTotal] at hTop
  exact (by exact_mod_cast hSize : (_ : ℝ) ≤ p.eval bound).trans hTop

end QSampVerif.HNTest.NativeLabel
