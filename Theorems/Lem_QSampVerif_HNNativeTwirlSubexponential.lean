import Theorems.Lem_QSampVerif_HNNativeTwirlDistribution
import Theorems.Lem_QSampVerif_HNSourceSubexponential

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket

private theorem addGateCount {m : ℕ} (a b : Layered m) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private theorem nativePrefixWord_size (n k : ℕ) (r : Qubits k) :
    numInstr (nativeTwirlPrefixWord n k r) ≤ 7 * k := by
  induction k with
  | zero => simp [nativeTwirlPrefixWord, numInstr]
  | succ k ih =>
    change numInstr ((if r 0 then
      (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) else []) ++
        nativeTwirlPrefixWord n k (Fin.tail r)) ≤ _
    have hPref := ih (Fin.tail r)
    rw [addGateCount]
    have hGate : numInstr (if r 0 then
        (if h : k < 19 then nativeSourceTwirlWord n ⟨k, h⟩ else []) else []) ≤ 7 := by
      split
      · split
        · exact nativeSourceTwirlWord_size _ _
        · simp [numInstr]
      · simp [numInstr]
    omega

theorem nativeTwirlOuterWord_size (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits j.val) :
    numInstr (nativeTwirlOuterWord n j usePauli bits) ≤ 133 := by
  have hPref := nativePrefixWord_size n j.val bits
  have hGate := nativeSourceTwirlWord_size n j
  have hj := j.isLt
  rw [nativeTwirlOuterWord, addGateCount]
  cases usePauli <;> simp [numInstr] at * <;> omega

/-- Local dimensions and instruction counts of the physical retained source
and the distinguisher's continuation. -/
def nativeTwirlLocalSize {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (continuationGates : ℕ) : ℕ :=
  n + first.inW.length + first.outW.length + numInstr first.circ +
    B.outW.length + numInstr B.circ + numInstr prep + parityFactorBudget B + continuationGates

private def nativeTwirlReplyLen := 2 * Question.frameWidth 9 + 1

private noncomputable def nativeTwirlSizePolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let ℓ := Polynomial.C nativeTwirlReplyLen
  let selector := Polynomial.C (152 ^ 58)
  let width := 10 * x + 10
  let response := (x + 1) * (x + 1) * (x * 1902058) + x * (3 + 35 * (126 * (x + 1) + 92)) + x
  2 * (x + 117 + x + width + ℓ) + 4 * x + ℓ + x + x +
    (x + (58 + selector * (6 * (8 * (2 * x) + 2 * x) + 3) + 3) + x + 4) +
    response + 1

private theorem regularTagWidth_count (n : ℕ) : regularTagWidth n = n + 117 := by
  have h (p k : ℕ) : NativeFiniteChoice.width p k = p + 2 * k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [NativeFiniteChoice.width, ih]; omega
  change NativeFiniteChoice.width (n + 1) 58 = n + 117
  rw [h]

private theorem nativeDephasingSize_eval_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (c : Layered (regularTagWidth n)) {K N m : ℕ}
    (hLocal : nativeTwirlLocalSize first B prep (numInstr c) ≤ m)
    (hK : K ≤ m) (hN : N ≤ m) :
    nativeDephasingPacketSize first B prep c K N nativeTwirlReplyLen ≤ nativeTwirlSizePolynomial.eval m := by
  unfold nativeTwirlLocalSize at hLocal
  have hn : n ≤ m := by omega
  have hIn : first.inW.length ≤ m := by omega
  have hOut : first.outW.length ≤ m := by omega
  have hFirst : numInstr first.circ ≤ m := by omega
  have hBOut : B.outW.length ≤ m := by omega
  have hBCirc : numInstr B.circ ≤ m := by omega
  have hPrep : numInstr prep ≤ m := by omega
  have hParity : parityFactorBudget B ≤ m := by omega
  have hC : numInstr c ≤ m := by omega
  have hWidth : NativePacket.width K N first.inW.length ≤ 10 * m + 10 := by
    simp only [NativePacket.width, NativePacket.inputs, NativeProgramInterpreter.width]
    omega
  have hLoad : responseLoadCost first.inW ≤ m * (3 + 35 * (126 * (m + 1) + 92)) :=
    (responseLoadCost_le first.inW).trans (by gcongr)
  unfold nativeDephasingPacketSize nativeTwirlSizePolynomial
  simp only [regularTagWidth_count, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
  have hWidth₂ : n + 117 + first.outW.length + NativePacket.width K N first.inW.length +
        nativeTwirlReplyLen ≤ m + 117 + m + (10 * m + 10) + nativeTwirlReplyLen := by omega
  have hKeys : 2 * (K + N) ≤ 4 * m := by omega
  have hDilation : 6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3 ≤
      6 * (8 * (2 * m) + 2 * m) + 3 := by omega
  have hResponse : (K + 1) * (N + 1) * (first.inW.length * 1902058) ≤
      (m + 1) * (m + 1) * (m * 1902058) := by gcongr
  have hGroup := Nat.mul_le_mul_left (152 ^ 58) hDilation
  omega

private noncomputable def nativeTwirlCapsPolynomial (keyCap cipherCap : Polynomial ℕ) : Polynomial ℕ :=
  nativeTwirlSizePolynomial.comp (Polynomial.X + 160 + keyCap + cipherCap)

private theorem retainedSourcePacketSize_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (reply : Str) (hReply : reply.length = nativeTwirlReplyLen) (key cipher : Polynomial ℕ)
    {κ L m : ℕ} (hScale : κ + L ≤ m)
    (hLocal : nativeTwirlLocalSize first B prep (numInstr c) ≤ m + 133) :
    ((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver (key.eval (κ + L))
      (cipher.eval (κ + L)) reply).size ≤ (nativeTwirlCapsPolynomial key cipher).eval m := by
  let f := Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c
  let t := m + 160 + key.eval m + cipher.eval m
  have hChart : numInstr retainedDataTagCircuit = 27 := by decide
  have hf : numInstr f = 27 + numInstr c := by
    rw [show f = Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c from rfl,
      addGateCount, NativeRoutedLookup.embedCircuit_numInstr, hChart]
  have htLocal : nativeTwirlLocalSize first B prep (numInstr f) ≤ t := by
    unfold nativeTwirlLocalSize at *
    rw [hf]
    unfold t
    omega
  have hKey : key.eval (κ + L) ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
  have hCipher : cipher.eval (κ + L) ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
  have hPacket := nativeDephasingPacket_size_le first B prep anchor f answer 2 false
    (key.eval (κ + L)) (cipher.eval (κ + L)) reply
  rw [hReply] at hPacket
  refine hPacket.trans ((nativeDephasingSize_eval_le first B prep f htLocal hKey hCipher).trans_eq ?_)
  simp only [nativeTwirlCapsPolynomial, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, t]

/-- Security and length guarantees for every native packet used by the flag
dephasing proof, at the same security parameter as the physical twirl. -/
def NativeFlagPacketSecurity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (c : Layered (regularTagWidth n)) (η : ℝ) : Prop :=
  ∃ (K N : ℕ) (σ : ℝ),
    (∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N) ∧
    (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) ≤ σ ∧
    ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η

/-- A polynomial security parameter supplies all literal forced-axis source
comparisons, including the twirl prefix before any native continuation. The
same tolerance bounds every native dephasing packet. -/
theorem nativeTwirlForcedResidual_of_subexp {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      ∀ (simulation loss : ℝ), 0 ≤ simulation →
        ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
          let κ := μ ^ b
          Real.exp (loss * (μ : ℝ)^2) * (20 * η μ) ≤ Real.exp (-(μ : ℝ)) ∧
          ∀ {n : ℕ} (L : ℕ) (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
            (requested reference : Question 9) (_hRequested : requested.jointSize ≤ 3)
            (_hReference : reference.jointSize ≤ 3)
            (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (m : ℕ),
            nativeTwirlLocalSize first B prep (numInstr c) ≤ m →
            κ + L ≤ m →
            (m : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
            let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
            (|nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
              ∑ i : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) i.val
                (sourceDensity reference - physicalRetainedForcedDensity S κ L first B prep anchor i))| ≤ 20 * η μ) ∧
            NativeFlagPacketSecurity S κ L first B prep c (η μ) := by
  obtain ⟨key, cipher, hCap⟩ := sourcePacketLengths_polynomial hS.1
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  refine ⟨b, η, hb, hη, ?_⟩
  intro simulation loss hSimulation
  let p := nativeTwirlCapsPolynomial key cipher
  let budget := ((p.eval 1 : ℕ) : ℝ) + (p.natDegree : ℝ) * (simulation + 1)
  obtain ⟨μ₀, hThreshold⟩ := hSecure budget (loss + 20)
  refine ⟨max 1 μ₀, fun μ hμ => ?_⟩
  have hPos : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hPosR : (1 : ℝ) ≤ μ := by exact_mod_cast hPos
  obtain ⟨hAdversary, _, hLoss⟩ := hThreshold μ ((le_max_right _ _).trans hμ)
  refine ⟨?_, ?_⟩
  · have hTwenty : (20 : ℝ) ≤ Real.exp (20 * (μ : ℝ)^2) := by
      exact (show (20 : ℝ) ≤ 20 * (μ : ℝ)^2 + 1 by nlinarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (loss * (μ : ℝ)^2) * (Real.exp (20 * (μ : ℝ)^2) * η μ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwenty (hη μ).le) (Real.exp_pos _).le
      _ = Real.exp ((loss + 20) * (μ : ℝ)^2) * η μ := by
        rw [← mul_assoc, ← Real.exp_add, add_mul]
      _ ≤ _ := hLoss
  · intro n L first B prep anchor requested reference hRequested hReference c answer m hLocal hScale hm
    let ℓ := Question.frameWidth 9
    have hBound : ((p.eval m : ℕ) : ℝ) ≤ Real.exp (budget * (μ : ℝ)^2) :=
      natPolynomial_eval_le_exp p hPos hSimulation hm
    have hFlag : NativeFlagPacketSecurity S (μ ^ b) L first B prep c (η μ) := by
      let K := key.eval (μ ^ b + L)
      let N := cipher.eval (μ ^ b + L)
      let t := m + 160 + key.eval m + cipher.eval m
      have hKey : K ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
      have hCipher : N ≤ t := (evalNat_monotone _ hScale).trans (by dsimp [t]; omega)
      have hLocal' : nativeTwirlLocalSize first B prep (numInstr c) ≤ t := hLocal.trans (by dsimp [t]; omega)
      have hBudget := nativeDephasingSize_eval_le first B prep c hLocal' hKey hCipher
      have hEval : nativeTwirlSizePolynomial.eval t = p.eval m := by
        simp only [p, nativeTwirlCapsPolynomial, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_ofNat, t]
      rw [hEval] at hBudget
      exact ⟨K, N, Real.exp (budget * (μ : ℝ)^2), hCap _ _,
        (Nat.cast_le.mpr hBudget).trans hBound, hAdversary L⟩
    refine ⟨?_, hFlag⟩
    have hReply (q r : Question 9) (hq : q.jointSize ≤ 3) (hr : r.jointSize ≤ 3) :
        (true :: q.fixedCode ℓ ++ r.fixedCode ℓ).length = nativeTwirlReplyLen := by
      simp only [List.length_cons, List.length_append, ℓ, sourceQuestion_frame_length q hq,
        sourceQuestion_frame_length r hr, nativeTwirlReplyLen]
      omega
    apply nativeTwirlForcedResidual_le S (μ ^ b) L (key.eval (μ ^ b + L)) (cipher.eval (μ ^ b + L))
      first B prep anchor requested reference hRequested hReference c answer (Real.exp (budget * (μ : ℝ)^2))
      (η μ) (hCap (μ ^ b) L) _ _ (hAdversary L)
    · exact (Nat.cast_le.mpr (retainedSourcePacketSize_le first B prep anchor c answer _
        (hReply requested reference hRequested hReference) key cipher hScale (hLocal.trans (by omega)))).trans hBound
    · intro i axes r coins
      have hAlt : (forcedSourceQuestion i axes).jointSize ≤ 3 := by
        change 0 ≤ 3
        decide
      have hGates := nativeTwirlOuterWord_size n i r coins
      have hLocal' : nativeTwirlLocalSize first B prep (numInstr (nativeTwirlOuterWord n i r coins ++ c)) ≤ m + 133 := by
        rw [addGateCount]
        unfold nativeTwirlLocalSize at *
        omega
      exact (Nat.cast_le.mpr (retainedSourcePacketSize_le first B prep anchor _ answer _
        (hReply reference _ hReference hAlt) key cipher hScale hLocal')).trans hBound

end QSampVerif.HNTest
