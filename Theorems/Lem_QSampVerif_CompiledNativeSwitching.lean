import Theorems.Lem_QSampVerif_NativeDifferencePacket
import Theorems.Lem_QSampVerif_NativeParityReflection
import Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

theorem framedDifferenceMass_eq {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Str) :
    let ψ := runLayered prep (zeroState n)
    encryptedDifferenceMass S κ L ℓ first prep a b q =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        let φ := compiledCHSHFirstState S κ L ℓ first q ψ r
        bornWeight (runLayered a φ - runLayered b φ) := by
  dsimp only
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [encryptedDifferenceMass, Fintype.sum_prod_type, compiledCHSHFirstState, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 q (List.ofFn e)
  let φ := project first.outW r (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n))))
  change c * bornWeight (runLayered a φ - runLayered b φ) =
    bornWeight (runLayered a (Complex.ofReal (Real.sqrt c) • φ) - runLayered b (Complex.ofReal (Real.sqrt c) • φ))
  rw [Steane.runLayered_smul, Steane.runLayered_smul, ← smul_sub, bornWeight_scaleSqrt c hc]

private theorem summed_switching_reflection {n : ℕ} {R : Type*} [Fintype R]
    (B : RoundStep n) (msg : Str) (mask : List (Fin B.outW.length)) (a b : Layered n)
    (φ : R → QState n) (expected : R → Bool) (ε : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ φ r)) ≤ ε) :
    let lift := B.nativeParityReflection msg mask
    (∑ r, bornWeight (runLayered (lift ++ a) (φ r) - runLayered (lift ++ b) (φ r))) ≤
      2 * (∑ r, bornWeight (runLayered a (φ r) - runLayered b (φ r))) + 32 * ε := by
  let T : QState n →ₗ[ℂ] QState n := nativeCircuitLinear a - nativeCircuitLinear b
  let read := parityReport (mask.map Fin.val)
  let U (v : QState n) := B.responseSign msg read *ᵥ v
  let lift := B.nativeParityReflection msg mask
  have hT (v : QState n) : T v = runLayered a v - runLayered b v := by
    simp [T, LinearMap.sub_apply, nativeCircuitLinear_apply]
  have hNorm (v : QState n) : bornWeight (T v) ≤ 4 * bornWeight v := by
    rw [hT]
    calc
      _ ≤ 2 * bornWeight (runLayered a v) + 2 * bornWeight (runLayered b v) := bornWeight_sub_le _ _
      _ = _ := by
        have ha : bornWeight (runLayered a v) = bornWeight v := runLayered_preserves_born_weight _ _
        have hb : bornWeight (runLayered b v) = bornWeight v := runLayered_preserves_born_weight _ _
        rw [ha, hb]
        ring
  have hLift (c : Layered n) (v : QState n) : runLayered (lift ++ c) v = runLayered c (U v) := by
    have h : runLayered (lift ++ c) v = runLayered c (runLayered lift v) := List.foldl_append
    rw [h, show runLayered lift v = U v from B.nativeParityReflection_run _ _ _]
  have hs (r : R) := (switching_branch T U (φ r) (expected r) 4 hNorm).1
  have hd (r : R) := B.responseSign_bit_branch_defect msg (expected r) read (φ r)
  have hLocal (r : R) :
      bornWeight (runLayered (lift ++ a) (φ r) - runLayered (lift ++ b) (φ r)) ≤
        2 * bornWeight (runLayered a (φ r) - runLayered b (φ r)) +
          32 * bornWeight ((1 - B.responseEffect msg (fun w => decide (read w = expected r))) *ᵥ φ r) := by
    have hu := hs r
    have hd' := hd r
    rw [hT, hT] at hu
    rw [hLift, hLift]
    change bornWeight (U (φ r) - answerSign (expected r) • φ r) = _ at hd'
    linarith [hu, hd']
  calc
    _ ≤ ∑ r, (2 * bornWeight (runLayered a (φ r) - runLayered b (φ r)) +
          32 * bornWeight ((1 - B.responseEffect msg (fun w => decide (read w = expected r))) *ᵥ φ r)) :=
      Finset.sum_le_sum fun r _ => hLocal r
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hLabel (by norm_num))

/-- The two question comparisons and the recorded matching error control
the concrete parity insertion on the target question. -/
theorem encryptedDifferenceMass_switching_of_hiding {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first B : RoundStep n) (prep a b : Layered n) (target matched msg : Str)
    (mask : List (Fin B.outW.length)) (expected : CompiledCHSHRecord S κ L ℓ first.outW.length → Bool)
    (ε η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first matched (runLayered prep (zeroState n)) r)) ≤ ε) :
    let w := B.nativeParityReflection msg mask
    let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
    let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
    |mass₀ target - mass₀ matched| ≤ 4 * η →
    |mass₁ target - mass₁ matched| ≤ 4 * η →
    mass₁ target ≤ 2 * mass₀ target + 32 * ε + 12 * η := by
  dsimp only
  intro h₀ h₁
  let w := B.nativeParityReflection msg mask
  let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
  let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
  have hMid : mass₁ matched ≤ 2 * mass₀ matched + 32 * ε := by
    unfold mass₀ mass₁
    rw [framedDifferenceMass_eq, framedDifferenceMass_eq]
    exact summed_switching_reflection B msg mask a b _ expected ε hLabel
  change mass₁ target ≤ 2 * mass₀ target + 32 * ε + 12 * η
  linarith [(abs_le.mp h₀).1, (abs_le.mp h₁).2]

/-- Right insertion of a compiled parity reflection between different
encrypted questions. Both changes of question use concrete native CPA tests. -/
theorem native_compiled_switching_bit {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first B : RoundStep n)
    (hIn : first.inW.Nodup) (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ t, (q t).length = ℓ)
    (msg : Str) (mask : List (Fin B.outW.length)) (expected : CompiledCHSHRecord S κ L ℓ first.outW.length → Bool)
    (ε σ η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg
      (fun w => decide (parityReport (mask.map Fin.val) w = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first (q true) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let w := B.nativeParityReflection msg mask
    let reply := true :: q false ++ q true
    (↑((forgottenDifferencePacketTest first hIn prep a b).cpaProver K C reply).size : ℝ) ≤ σ →
    (↑((forgottenDifferencePacketTest first hIn prep (w ++ a) (w ++ b)).cpaProver K C reply).size : ℝ) ≤ σ →
    encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b) (q false) ≤
      2 * encryptedDifferenceMass S κ L ℓ first prep a b (q false) + 32 * ε + 12 * η := by
  dsimp only
  intro hSize₀ hSize₁
  let w := B.nativeParityReflection msg mask
  let mass₀ := encryptedDifferenceMass S κ L ℓ first prep a b
  let mass₁ := encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b)
  have h₀ : |mass₀ (q false) - mass₀ (q true)| ≤ 4 * η :=
    encryptedDifferenceMass_hiding S κ L ℓ K C first hIn prep a b q hLen hCap σ η hSize₀ hSecure
  have h₁ : |mass₁ (q false) - mass₁ (q true)| ≤ 4 * η :=
    encryptedDifferenceMass_hiding S κ L ℓ K C first hIn prep (w ++ a) (w ++ b) q hLen hCap σ η hSize₁ hSecure
  exact encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep a b (q false) (q true) msg mask
    expected ε η hLabel h₀ h₁

/-- The same native switching comparison when the verifier checks the complete
second report against the decrypted first report. -/
theorem native_compiled_switching {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first B : RoundStep n)
    (hIn : first.inW.Nodup) (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ t, (q t).length = ℓ)
    (msg : Str) (mask : List (Fin B.outW.length)) (label : CompiledCHSHRecord S κ L ℓ first.outW.length → Str)
    (ε σ η : ℝ)
    (hLabel : (∑ r, bornWeight ((1 - B.responseEffect msg (fun w => decide (w = label r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first (q true) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let w := B.nativeParityReflection msg mask
    let reply := true :: q false ++ q true
    (↑((forgottenDifferencePacketTest first hIn prep a b).cpaProver K C reply).size : ℝ) ≤ σ →
    (↑((forgottenDifferencePacketTest first hIn prep (w ++ a) (w ++ b)).cpaProver K C reply).size : ℝ) ≤ σ →
    encryptedDifferenceMass S κ L ℓ first prep (w ++ a) (w ++ b) (q false) ≤
      2 * encryptedDifferenceMass S κ L ℓ first prep a b (q false) + 32 * ε + 12 * η := by
  apply native_compiled_switching_bit S κ L ℓ K C first B hIn prep a b q hLen msg mask
    (fun r => parityReport (mask.map Fin.val) (label r)) ε σ η _ hCap hSecure
  exact (Finset.sum_le_sum fun r _ => B.responseSign_label_consistency_le msg (label r)
    (parityReport (mask.map Fin.val)) _).trans hLabel

end QSampVerif
