import Theorems.Lem_QSampVerif_HNNativeTwirlChannels
import Theorems.Lem_QSampVerif_HNNativeDephasingCpa

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Matrix

private noncomputable def readoutDiagonal {m : ℕ} (answer : Fin m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] ℝ where
  toFun ρ := ∑ x : Qubits m, if x answer then (ρ x x).re else 0
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases x answer <;> simp
  map_smul' r a := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases x answer <;> simp [Complex.real_smul]

/-- Accepting the output bit of a literal native circuit is a real-linear
functional on its incoming density operator. -/
noncomputable def nativeWordReadout {m : ℕ} (c : Layered m) (answer : Fin m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] ℝ :=
  (readoutDiagonal answer).comp (nativeWordChannel c)

theorem nativeWordReadout_append {m : ℕ} (a b : Layered m) (answer : Fin m) :
    nativeWordReadout (a ++ b) answer = (nativeWordReadout b answer).comp (nativeWordChannel a) := by
  rw [nativeWordReadout, nativeWordChannel_append, ← LinearMap.comp_assoc]
  rfl

theorem nativeWordReadout_dyad {m : ℕ} (c : Layered m) (answer : Fin m) (v : QState m) :
    nativeWordReadout c answer (Matrix.vecMulVec v (star v)) =
      ∑ x : Qubits m, if x answer then ‖runLayered c v x‖ ^ 2 else 0 := by
  simp only [nativeWordReadout, LinearMap.comp_apply, nativeWordChannel_dyad]
  unfold readoutDiagonal
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x answer = true
  · simp only [h, if_true, Matrix.vecMulVec_apply,
      Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · simp only [h, Bool.false_eq_true, if_false]

private def retainedContinuation {n : ℕ} (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit ++ c

/-- Aggregate every original first response while keeping the full native
data, flag and residual state after the implemented extraction. -/
noncomputable def physicalRetainedSourceDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  let ℓ := Question.frameWidth 9
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    let v := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ r)
    Matrix.vecMulVec v (star v)

/-- The direct packet circuit for a continuation of the retained native
extraction. It never reads the decoded first response or the secret key. -/
def nativeRetainedSourcePacket {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :=
  nativeDephasingPacket first B prep anchor (retainedContinuation c) answer 2 false

private theorem retainedContinuation_apply {n : ℕ} (c : Layered (regularTagWidth n))
    (v : ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (retainedContinuation c) (signedNativeChart n v) = runLayered c (retainedSignedDataChart n v) := by
  have hRun : runLayered (retainedContinuation c) (signedNativeChart n v) =
      runLayered c (runLayered (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit)
        (signedNativeChart n v)) := List.foldl_append
  rw [hRun]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rfl

theorem nativeRetainedSourcePacket_value {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q : Question 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :
    (nativeRetainedSourcePacket first B prep anchor c answer).encryptedPacketValue S κ L
        (Question.frameWidth 9) (q.fixedCode (Question.frameWidth 9)) =
      nativeWordReadout c answer (physicalRetainedSourceDensity S κ L first B prep anchor q) := by
  let w := retainedContinuation c
  let D := dephasingPacketDetector B anchor 0 (nativeSignedDetector w answer) 2 false
  let e := regularTagInputWire n
  let T := nativeRetainedSourcePacket first B prep anchor c answer
  have hRealize : RealizesSourceDetector first prep D T :=
    nativeEventPacketTest_realizes first prep e (nativeDephasingReadoutWord B anchor 2 false w) answer D
      (nativeDephasingReadoutWord_value B anchor w answer 2 false)
  rw [← sourceDetectorValue_eq_packet S κ L first prep D T hRealize]
  simp only [sourceDetectorValue, physicalRetainedSourceDensity, map_sum, nativeWordReadout_dyad,
    dephasingEnsembleWeight]
  refine Finset.sum_congr rfl fun r _ => ?_
  let ℓ := Question.frameWidth 9
  let ψ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n)) r
  let v := sourceSignedDilation B anchor *ᵥ ψ
  have hD : D ψ = nativeSignedDetector w answer v := by
    simp only [D, dephasingPacketDetector, Bool.false_eq_true, if_false, dephasingInputDetectors]
    rfl
  rw [hD]
  unfold bornWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  have hEval : (nativeSignedDetector w answer v) x =
      if x answer then runLayered w (signedNativeChart n v) x else 0 := by
    simp only [nativeSignedDetector, LinearMap.comp_apply, nativeCircuitLinear_apply]
    rfl
  rw [hEval, retainedContinuation_apply]
  cases x answer <;> simp [v, ψ, ℓ]

/-- On the retained physical source, the same concrete native continuation
has indistinguishable acceptance for any two framed first questions. -/
theorem nativeRetainedSource_hiding {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (q p : Question 9)
    (hq : q.jointSize ≤ 3) (hp : p.jointSize ≤ 3) (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |nativeWordReadout c answer
      (physicalRetainedSourceDensity S κ L first B prep anchor q -
       physicalRetainedSourceDensity S κ L first B prep anchor p)| ≤ η := by
  let ℓ := Question.frameWidth 9
  let s (b : Bool) := if b then p.fixedCode ℓ else q.fixedCode ℓ
  have hLen (b : Bool) : (s b).length = ℓ := by
    cases b
    · exact sourceQuestion_frame_length q hq
    · exact sourceQuestion_frame_length p hp
  have hPayload (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (s b) (List.ofFn e)).length ≤ N :=
    hCap g e (s b) (hLen b)
  rw [map_sub, ← nativeRetainedSourcePacket_value S κ L first B prep anchor q c answer,
    ← nativeRetainedSourcePacket_value S κ L first B prep anchor p c answer]
  exact (nativeRetainedSourcePacket first B prep anchor c answer).encryptedPacketValue_hiding
    S κ L ℓ K N s hLen hPayload σ η hSize hSecure

private theorem abs_fairAverage_le {k : ℕ} (f : Qubits k → ℝ) (η : ℝ)
    (h : ∀ r, |f r| ≤ η) : |((1 / 2 : ℝ) ^ k) * ∑ r, f r| ≤ η := by
  have hz : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hNorm : ((1 / 2 : ℝ) ^ k) * (Fintype.card (Qubits k) : ℝ) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  calc
    _ = ((1 / 2 : ℝ) ^ k) * |∑ r, f r| := by rw [abs_mul, abs_of_nonneg hz]
    _ ≤ ((1 / 2 : ℝ) ^ k) * ∑ r, |f r| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hz
    _ ≤ ((1 / 2 : ℝ) ^ k) * ∑ _ : Qubits k, η :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h r) hz
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hNorm, one_mul]

/-- A comparison for each physical coin branch bounds the corresponding
half difference in the nineteen-term twirl. -/
theorem nativeTwirlReadoutGap_le {n : ℕ} (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (j : Fin 19) (η : ℝ) (Δ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ)
    (hBranch : ∀ (b : Bool) (bits : Qubits j.val),
      |nativeWordReadout (nativeTwirlOuterWord n j b bits ++ c) answer Δ| ≤ η) :
    |nativeWordReadout c answer (sourceTwirlTerm (nativeTwirlGenerator n) j.val Δ)| ≤ η := by
  let P (b : Bool) := ((1 / 2 : ℝ) ^ j.val) *
    ∑ bits : Qubits j.val, nativeWordReadout (nativeTwirlOuterWord n j b bits ++ c) answer Δ
  have hP (b : Bool) : |P b| ≤ η := abs_fairAverage_le _ _ (hBranch b)
  rw [nativeSourceTwirlTerm_eq]
  simp only [map_smul, map_sub, map_sum, smul_eq_mul]
  have hRead (b : Bool) (r : Qubits j.val) :
      (nativeWordReadout c answer) ((nativeWordChannel (nativeTwirlOuterWord n j b r)) Δ) =
        nativeWordReadout (nativeTwirlOuterWord n j b r ++ c) answer Δ := by
    rw [nativeWordReadout_append, LinearMap.comp_apply]
  simp only [hRead]
  change |(1 / 2 : ℝ) * (P false - P true)| ≤ η
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (|P false| + |P true|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (η + η) := by gcongr <;> exact hP _
    _ = _ := by ring

/-- The native implementation of the thirty-nine source comparisons
bounds the outcome-forgotten residual after any native continuation. -/
theorem nativeTwirlHidingResidual_le {n : ℕ} (S : QFHEScheme) (κ L K N : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (requested reference : Question 9) (alternate : Fin 19 → Question 9)
    (hRequested : requested.jointSize ≤ 3) (hReference : reference.jointSize ≤ 3)
    (hAlternate : ∀ j, (alternate j).jointSize ≤ 3)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSizeReq : (((nativeRetainedSourcePacket first B prep anchor c answer).cpaProver K N
      (true :: requested.fixedCode (Question.frameWidth 9) ++ reference.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSizeAlt : ∀ (j : Fin 19) (b : Bool) (bits : Qubits j.val),
      (((nativeRetainedSourcePacket first B prep anchor (nativeTwirlOuterWord n j b bits ++ c) answer).cpaProver K N
        (true :: reference.fixedCode (Question.frameWidth 9) ++ (alternate j).fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
    |nativeWordReadout c answer ((sourceDensity requested - sourceDensity reference) +
      ∑ j : Fin 19, sourceTwirlTerm (nativeTwirlGenerator n) j.val (sourceDensity reference - sourceDensity (alternate j)))| ≤ 20 * η := by
  let sourceDensity := physicalRetainedSourceDensity S κ L first B prep anchor
  apply source_hiding_residual_bound (nativeWordReadout c answer)
    (fun j => sourceTwirlTerm (nativeTwirlGenerator n) j.val) (sourceDensity requested) (sourceDensity reference)
    (fun j => sourceDensity (alternate j)) η
  · exact nativeRetainedSource_hiding S κ L K N first B prep anchor requested reference
      hRequested hReference c answer σ η hCap hSizeReq hSecure
  · intro j
    apply nativeTwirlReadoutGap_le
    intro b bits
    exact nativeRetainedSource_hiding S κ L K N first B prep anchor reference (alternate j)
      hReference (hAlternate j) (nativeTwirlOuterWord n j b bits ++ c) answer σ η hCap
      (hSizeAlt j b bits) hSecure

end QSampVerif.HNTest
