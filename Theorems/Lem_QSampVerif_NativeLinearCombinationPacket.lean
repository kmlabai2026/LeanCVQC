import Theorems.Lem_QSampVerif_NativeBlankRegister
import Theorems.Lem_QSampVerif_NativeLinearCombinationFlag
import Theorems.Lem_QSampVerif_NativePacketCpaRounds
import Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFiniteChoice

private theorem freshReport_withPacket {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    NativeForgottenReport.freshReport out ψ = withPacket ψ (fun _ => false) := by
  funext z
  have h : (∀ i : Fin out.length, z (NativeForgottenReport.reportWire n out.length i) = false) ↔
      z ∘ packetWire n out.length = (fun _ => false) := ⟨funext, congrFun⟩
  simp only [NativeForgottenReport.freshReport, withPacket, h]
  rfl

private def combinationWire (n saved k : ℕ) : Fin n ↪ Fin (width (n + saved + 1) k) :=
  ((coreWire n saved).trans (coreWire (n + saved) 1)).trans (bodyWire (n + saved + 1) k)

private noncomputable def combinationInput {n : ℕ} (out : List (Fin n)) (k : ℕ) (ψ : QState n) :
    QState (width (n + out.length + 1) k) :=
  state k (blankLabels k (withPacket (NativeForgottenReport.freshReport out ψ) (fun _ : Fin 1 => false)))

private theorem combinationInput_eq {n : ℕ} (out : List (Fin n)) (k : ℕ) (ψ : QState n) :
    combinationInput out k ψ = Steane.onRegister (combinationWire n out.length k) ψ := by
  unfold combinationInput combinationWire
  rw [blankLabels_onRegister, Steane.withPacket_zero_onRegister, freshReport_withPacket,
    Steane.withPacket_zero_onRegister, Steane.onRegister_comp, Steane.onRegister_comp]
  rfl

private def combinationRound {n : ℕ} (s : RoundStep n) (saved k : ℕ) : RoundStep (width (n + saved + 1) k) where
  inW := s.inW.map (combinationWire n saved k)
  outW := s.outW.map (combinationWire n saved k)
  circ := Steane.embedCircuit (combinationWire n saved k) s.circ

private theorem combinationRound_run {n : ℕ} (out : List (Fin n)) (k : ℕ) (s : RoundStep n) (msg : Str) (ψ : QState n) :
    let step := combinationRound s out.length k
    runLayered step.circ (loadX step.inW msg (combinationInput out k ψ)) =
      combinationInput out k (runLayered s.circ (loadX s.inW msg ψ)) := by
  simp only [combinationRound, combinationInput_eq, Steane.onRegister_loadX, Steane.run_onRegister]

/-- The native test forms a coherent uniform sum of the supplied
continuations and ignores the original first report. -/
def forgottenCombinationPacketTest {n k : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep : Layered n) (words : Qubits k → Layered n) : FixedPacketTest (width (n + first.outW.length + 1) k) where
  prepare := Steane.embedCircuit (combinationWire n first.outW.length k) prep
  first := combinationRound first first.outW.length k
  firstDistinct := hIn.map (combinationWire n first.outW.length k).injective
  effect := linearCombinationFlag k (fun j => NativeForgottenReport.runWithForgottenReport first.outW (words j))
  answer := linearCombinationFlag_answer k

def forgottenCombinationPacketSizeBound {n : ℕ} (first : RoundStep n) (k K C replyLen prepSize gateCap : ℕ) : ℕ :=
  2 * (NativeFiniteChoice.width (n + first.outW.length + 1) k + NativePacket.width K C first.inW.length + replyLen) +
    2 * (K + C) + replyLen + prepSize + (2 * k + 152 ^ k * (first.outW.length + gateCap + 3)) +
    ((K + 1) * (C + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ) + 1

theorem forgottenCombinationPacketTest_size_le {n k : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep : Layered n) (words : Qubits k → Layered n) (K C : ℕ) (reply : Str) (replyLen gateCap : ℕ)
    (hReply : reply.length ≤ replyLen) (hSize : ∀ j, numInstr (words j) ≤ gateCap) :
    ((forgottenCombinationPacketTest first hIn prep words).cpaProver K C reply).size ≤
      forgottenCombinationPacketSizeBound first k K C replyLen (numInstr prep) gateCap := by
  let T := forgottenCombinationPacketTest first hIn prep words
  have hWidth : T.proverSize K C reply = NativeFiniteChoice.width (n + first.outW.length + 1) k +
      NativePacket.width K C first.inW.length + reply.length := by
    simp only [T, forgottenCombinationPacketTest, combinationRound, List.length_map, FixedPacketTest.proverSize,
      FixedPacketTest.dataSize, FixedPacketTest.packetSize]
  have hPrep : numInstr T.prepare = numInstr prep := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hInLen : T.first.inW.length = first.inW.length := List.length_map _
  have hCirc : numInstr T.first.circ = numInstr first.circ := NativeRoutedLookup.embedCircuit_numInstr _ _
  have h := T.cpaProver_size_le K C reply
  rw [hWidth, hPrep] at h
  have hApp (p q : Layered (n + first.outW.length)) : numInstr (p ++ q) = numInstr p + numInstr q := by simp [numInstr]
  have hWord (j : Qubits k) : numInstr (NativeForgottenReport.runWithForgottenReport first.outW (words j)) ≤
      first.outW.length + gateCap := by
    rw [NativeForgottenReport.runWithForgottenReport, hApp, NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add (NativeForgottenReport.copyReport_gate_count _) (hSize j)
  have hEffect : numInstr T.effect ≤ 2 * k + 152 ^ k * (first.outW.length + gateCap + 3) :=
    linearCombinationFlag_numInstr_le k _ _ hWord
  let bound (l gates : ℕ) := (K + 1) * (C + 1) * (l * 1902058) + l + gates
  have hResp := (response_numInstr_le T.first T.firstDistinct K C).trans_eq (congrArg₂ bound hInLen hCirc)
  change numInstr (response T.first T.firstDistinct K C) ≤
    (K + 1) * (C + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ at hResp
  change (T.cpaProver K C reply).size ≤ _
  unfold forgottenCombinationPacketSizeBound
  omega

private theorem forgottenCombination_bornWeight {n k : ℕ} (out : List (Fin n))
    (words : Qubits k → Layered n) (ψ : QState n) :
    bornWeight (∑ i, runLayered (NativeForgottenReport.runWithForgottenReport out (words i))
      (NativeForgottenReport.freshReport out ψ)) =
      ∑ r : Qubits out.length, bornWeight (∑ i, runLayered (words i) (project out r ψ)) := by
  let e : Qubits (n + out.length) ≃ Qubits n × Qubits out.length :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let f (p : Qubits n × Qubits out.length) : ℝ := ‖∑ i, runLayered (words i) (project out p.2 ψ) p.1‖ ^ 2
  simp only [bornWeight, Finset.sum_apply, NativeForgottenReport.runWithForgottenReport_fiber]
  rw [Fintype.sum_equiv e _ f (by intro x; rfl), Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem forgottenCombinationPacketTest_value {n k : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep : Layered n) (words : Qubits k → Layered n) (ek ct : Str) :
    let T := forgottenCombinationPacketTest first hIn prep words
    let ψ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
    T.packetValue ek ct = (((2 : ℝ) ^ k)⁻¹)^2 *
      ∑ r : Qubits first.outW.length, bornWeight (∑ i, runLayered (words i) (project first.outW r ψ)) := by
  let w := combinationWire n first.outW.length k
  let φ := runLayered prep (zeroState n)
  have hPrep : runLayered (Steane.embedCircuit w prep) (zeroState (width (n + first.outW.length + 1) k)) =
      combinationInput first.outW k φ := by
    rw [← Steane.onRegister_zero w, Steane.run_onRegister, combinationInput_eq]
  dsimp only [forgottenCombinationPacketTest, FixedPacketTest.packetValue]
  rw [hPrep, combinationRound_run]
  have h := linearCombinationFlag_value k (fun i => NativeForgottenReport.runWithForgottenReport first.outW (words i))
    (NativeForgottenReport.freshReport first.outW (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) φ)))
  rw [forgottenCombination_bornWeight] at h
  exact h

noncomputable def encryptedCombinationMass {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first : RoundStep n) (prep : Layered n) (words : Qubits k → Layered n) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      let ct := S.enc κ keys.1 q (List.ofFn e)
      let ψ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n)))
      ∑ r : Qubits first.outW.length, bornWeight (∑ i, runLayered (words i) (project first.outW r ψ))

theorem framedCombinationMass_eq {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (q : Str) :
    let ψ := runLayered prep (zeroState n)
    encryptedCombinationMass S κ L ℓ first prep words q =
      ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
        bornWeight (∑ i, runLayered (words i) (compiledCHSHFirstState S κ L ℓ first q ψ r)) := by
  dsimp only
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [encryptedCombinationMass, Fintype.sum_prod_type, compiledCHSHFirstState, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 q (List.ofFn e)
  let φ := project first.outW r (runLayered first.circ
    (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n))))
  change c * bornWeight (∑ i, runLayered (words i) φ) =
    bornWeight (∑ i, runLayered (words i) (Complex.ofReal (Real.sqrt c) • φ))
  simp only [Steane.runLayered_smul, ← Finset.smul_sum, bornWeight_scaleSqrt c hc]

theorem encryptedCombinationMass_eq {n k : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (hIn : first.inW.Nodup) (prep : Layered n) (words : Qubits k → Layered n) (q : Str) :
    (forgottenCombinationPacketTest first hIn prep words).encryptedPacketValue S κ L ℓ q =
      (((2 : ℝ) ^ k)⁻¹)^2 * encryptedCombinationMass S κ L ℓ first prep words q := by
  simp only [FixedPacketTest.encryptedPacketValue, encryptedCombinationMass, forgottenCombinationPacketTest_value,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- An exact native one-bit IND-CPA experiment switches the mass of a
coherent sum across two equal-width encrypted source questions. -/
theorem encryptedCombinationMass_hiding {n k : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first : RoundStep n)
    (hIn : first.inW.Nodup) (prep : Layered n) (words : Qubits k → Layered n)
    (q : Bool → Str) (hLen : ∀ b, (q b).length = ℓ)
    (hCap : ∀ (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q b) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : (((forgottenCombinationPacketTest first hIn prep words).cpaProver K C
      (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |encryptedCombinationMass S κ L ℓ first prep words (q false) -
      encryptedCombinationMass S κ L ℓ first prep words (q true)| ≤ ((2 : ℝ) ^ k)^2 * η := by
  have h := (forgottenCombinationPacketTest first hIn prep words).encryptedPacketValue_hiding S κ L ℓ K C q hLen
    hCap σ η hSize hSecure
  rw [encryptedCombinationMass_eq, encryptedCombinationMass_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)] at h
  rw [inv_pow, inv_mul_eq_div] at h
  exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm _ _)

end QSampVerif
