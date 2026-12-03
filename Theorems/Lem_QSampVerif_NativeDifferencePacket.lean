import Theorems.Lem_QSampVerif_NativeCircuitInterference
import Theorems.Lem_QSampVerif_NativePacketCpaRounds

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket

private def appendRound {n : ℕ} (s : RoundStep n) (p : ℕ) : RoundStep (n + p) where
  inW := s.inW.map (coreWire n p)
  circ := Steane.embedCircuit (coreWire n p) s.circ
  outW := s.outW.map (coreWire n p)

private def controlRound {n : ℕ} (s : RoundStep n) : RoundStep (n + 1) where
  inW := s.inW.map (afterControl n)
  circ := Steane.embedCircuit (afterControl n) s.circ
  outW := s.outW.map (afterControl n)

private theorem loadX_afterControl {n : ℕ} (w : List (Fin n)) (m : Str) (ψ : QState n) :
    loadX (w.map (afterControl n)) m (zeroControlInput ψ) = zeroControlInput (loadX w m ψ) := by
  funext z
  let u := fun i => xor (z i) (xmask (w.map (afterControl n)) m i)
  have h0 : u 0 = z 0 := by
    have hz : ¬∃ i : Fin n, afterControl n i = 0 := fun ⟨i, hi⟩ => Fin.succ_ne_zero i hi
    change xor (z 0) (xmask (w.map (afterControl n)) m 0) = _
    rw [NativeRoundSerializer.xmask_outside _ _ _ _ hz, Bool.xor_false]
  have hTail : Fin.tail u = fun i => xor (Fin.tail z i) (xmask w m i) := by
    funext i
    change xor (z ((afterControl n) i)) (xmask (w.map (afterControl n)) m ((afterControl n) i)) = _
    rw [NativeRoundSerializer.xmask_embedded]
    rfl
  change zeroControlInput ψ u = _
  simp only [zeroControlInput, h0, hTail]
  rfl

private theorem embed_zeroControlInput {n : ℕ} (c : Layered n) (φ : QState n) :
    runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ) =
      zeroControlInput (runLayered c φ) := by
  funext z
  have hz : controlCons (z 0) (Fin.tail z) = z := Fin.cons_self_tail _
  have h (b : Bool) (x : Qubits n) :
      runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ) (controlCons b x) =
        zeroControlInput (runLayered c φ) (controlCons b x) := by
    have h' := congrFun (embedAfterControl_fiber c (zeroControlInput φ) b) x
    rw [h']
    cases b
    · rfl
    · exact congrFun (Steane.runLayered_zero c) _
  exact (congrArg (runLayered (Steane.embedCircuit (afterControl n) c) (zeroControlInput φ)) hz).symm.trans
    ((h (z 0) (Fin.tail z)).trans (congrArg (zeroControlInput (runLayered c φ)) hz))

private theorem zeroControl_zeroState (n : ℕ) : zeroControlInput (zeroState n) = zeroState (n + 1) := by
  funext z
  have h : z = (fun _ => false) ↔ z 0 = false ∧ Fin.tail z = (fun _ => false) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, ht⟩
      funext i
      exact Fin.cases (motive := fun j => z j = false) h0 (congrFun ht) i
  simp only [zeroControlInput, zeroState, h]
  cases z 0 <;> simp

private theorem freshReport_packet {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    NativeForgottenReport.freshReport out ψ = withPacket ψ (fun _ => false) := by
  funext z
  have h : (∀ i : Fin out.length, z (NativeForgottenReport.reportWire n out.length i) = false) ↔
      z ∘ packetWire n out.length = (fun _ => false) := ⟨funext, congrFun⟩
  simp only [NativeForgottenReport.freshReport, withPacket, h]
  rfl

private noncomputable def differenceInput {n : ℕ} (out : List (Fin n)) (ψ : QState n) :
    QState (n + out.length + 1 + 1) :=
  choiceFresh (zeroControlInput (NativeForgottenReport.freshReport out ψ))

private def differenceLift {n : ℕ} (out : List (Fin n)) (s : RoundStep n) : RoundStep (n + out.length + 1 + 1) :=
  appendRound (controlRound (appendRound s out.length)) 1

private theorem differenceInput_zero {n : ℕ} (out : List (Fin n)) :
    differenceInput out (zeroState n) = zeroState (n + out.length + 1 + 1) := by
  simp only [differenceInput, freshReport_packet, withPacket_zero, zeroControl_zeroState, choiceFresh]

private theorem differenceLift_response {n : ℕ} (out : List (Fin n)) (s : RoundStep n) (m : Str) (ψ : QState n) :
    let t := differenceLift out s
    runLayered t.circ (loadX t.inW m (differenceInput out ψ)) =
      differenceInput out (runLayered s.circ (loadX s.inW m ψ)) := by
  dsimp only [differenceLift, appendRound, controlRound, differenceInput, choiceFresh]
  rw [withPacket_load_core, withPacket_embed, loadX_afterControl, embed_zeroControlInput,
    freshReport_packet, withPacket_load_core, withPacket_embed, freshReport_packet]

private theorem differenceLift_nodup {n : ℕ} (out : List (Fin n)) (s : RoundStep n) (h : s.inW.Nodup) :
    (differenceLift out s).inW.Nodup :=
  ((h.map (coreWire n out.length).injective).map (afterControl (n + out.length)).injective).map
    (coreWire (n + out.length + 1) 1).injective

/-- Evaluate the squared difference of two native continuations after the same
physical first response, with its report copied into an unobserved reference. -/
def forgottenDifferencePacketTest {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep a b : Layered n) : FixedPacketTest (n + first.outW.length + 1 + 1) where
  prepare := (differenceLift first.outW ⟨[], prep, []⟩).circ
  first := differenceLift first.outW first
  firstDistinct := differenceLift_nodup first.outW first hIn
  effect := nativeForgottenDifferenceTest first.outW a b
  answer := coreWire (n + first.outW.length + 1) 1 0

def forgottenDifferencePacketSizeBound {n : ℕ} (first : RoundStep n) (K C replyLen prepSize wordSize : ℕ) : ℕ :=
  2 * (n + first.outW.length + 2 + width K C first.inW.length + replyLen) +
    2 * (K + C) + replyLen + prepSize + 75 * (2 * first.outW.length + wordSize) + 4 +
    ((K + 1) * (C + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ) + 1

/-- The native interference reduction increases the width and gate count
polynomially in the compiled prover and in the public packet length bounds. -/
theorem forgottenDifferencePacketTest_size_le {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep a b : Layered n) (K C : ℕ) (reply : Str) :
    ((forgottenDifferencePacketTest first hIn prep a b).cpaProver K C reply).size ≤
      forgottenDifferencePacketSizeBound first K C reply.length (numInstr prep) (numInstr a + numInstr b) := by
  let T := forgottenDifferencePacketTest first hIn prep a b
  have h := T.cpaProver_size_le K C reply
  have hEffect := nativeForgottenDifferenceTest_numInstr_le first.outW a b
  have hResp := response_numInstr_le T.first T.firstDistinct K C
  have hWidth : T.proverSize K C reply = n + first.outW.length + 2 + width K C first.inW.length + reply.length := by
    simp only [T, forgottenDifferencePacketTest, differenceLift, appendRound, controlRound, List.length_map,
      FixedPacketTest.proverSize, FixedPacketTest.dataSize, FixedPacketTest.packetSize]
  have hPrep : numInstr T.prepare = numInstr prep := by
    simp only [T, forgottenDifferencePacketTest, differenceLift, appendRound, controlRound,
      NativeRoutedLookup.embedCircuit_numInstr]
  have hInLen : T.first.inW.length = first.inW.length := by
    simp only [T, forgottenDifferencePacketTest, differenceLift, appendRound, controlRound, List.length_map]
  have hCirc : numInstr T.first.circ = numInstr first.circ := by
    simp only [T, forgottenDifferencePacketTest, differenceLift, appendRound, controlRound,
      NativeRoutedLookup.embedCircuit_numInstr]
  change numInstr T.effect ≤ _ at hEffect
  rw [hWidth, hPrep] at h
  let bound (l gates : ℕ) := (K + 1) * (C + 1) * (l * 1902058) + l + gates
  have hResp' := hResp.trans_eq (congrArg₂ bound hInLen hCirc)
  change numInstr (response T.first T.firstDistinct K C) ≤
    (K + 1) * (C + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ at hResp'
  change (T.cpaProver K C reply).size ≤ _
  unfold forgottenDifferencePacketSizeBound
  omega

theorem forgottenDifferencePacketTest_size_le_of_le {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep a b : Layered n) (K C : ℕ) (reply : Str) (replyLen wordSize : ℕ)
    (hReply : reply.length ≤ replyLen) (hWord : numInstr a + numInstr b ≤ wordSize) :
    ((forgottenDifferencePacketTest first hIn prep a b).cpaProver K C reply).size ≤
      forgottenDifferencePacketSizeBound first K C replyLen (numInstr prep) wordSize := by
  apply (forgottenDifferencePacketTest_size_le first hIn prep a b K C reply).trans
  unfold forgottenDifferencePacketSizeBound
  omega

theorem forgottenDifferencePacketTest_value {n : ℕ} (first : RoundStep n) (hIn : first.inW.Nodup)
    (prep a b : Layered n) (ek ct : Str) :
    let T := forgottenDifferencePacketTest first hIn prep a b
    let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
    T.packetValue ek ct = (1 / 4 : ℝ) * ∑ r : Qubits first.outW.length,
      bornWeight (runLayered a (project first.outW r φ) - runLayered b (project first.outW r φ)) := by
  let s : RoundStep n := ⟨[], prep, []⟩
  have hPrep := differenceLift_response first.outW s [] (zeroState n)
  have hNil {m : ℕ} (v : QState m) : loadX [] [] v = v := by
    unfold loadX
    have h (i : Fin m) : xmask [] [] i = false := rfl
    simp only [h, Bool.xor_false]
  change runLayered (differenceLift first.outW s).circ (loadX [] [] (differenceInput first.outW (zeroState n))) =
    differenceInput first.outW (runLayered prep (loadX [] [] (zeroState n))) at hPrep
  rw [hNil, hNil, differenceInput_zero] at hPrep
  simp only [forgottenDifferencePacketTest, FixedPacketTest.packetValue, hPrep, s]
  rw [differenceLift_response]
  exact nativeForgottenDifferenceTest_value first.outW a b _

noncomputable def encryptedDifferenceMass {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (prep a b : Layered n) (q : Str) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
      let ct := S.enc κ keys.1 q (List.ofFn e)
      let φ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) (runLayered prep (zeroState n)))
      ∑ r : Qubits first.outW.length, bornWeight
        (runLayered a (project first.outW r φ) - runLayered b (project first.outW r φ))

theorem encryptedDifferenceMass_eq {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ) (first : RoundStep n)
    (hIn : first.inW.Nodup) (prep a b : Layered n) (q : Str) :
    (forgottenDifferencePacketTest first hIn prep a b).encryptedPacketValue S κ L ℓ q =
      (1 / 4 : ℝ) * encryptedDifferenceMass S κ L ℓ first prep a b q := by
  simp only [FixedPacketTest.encryptedPacketValue, encryptedDifferenceMass, forgottenDifferencePacketTest_value,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- A bounded native adversary switches the same squared difference of
circuits between two encrypted questions, including the unobserved first answer. -/
theorem encryptedDifferenceMass_hiding {n : ℕ} (S : QFHEScheme) (κ L ℓ K C : ℕ) (first : RoundStep n)
    (hIn : first.inW.Nodup) (prep a b : Layered n) (q : Bool → Str) (hLen : ∀ x, (q x).length = ℓ)
    (hCap : ∀ (x : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (q x) (List.ofFn e)).length ≤ C)
    (σ η : ℝ) (hSize : (↑((forgottenDifferencePacketTest first hIn prep a b).cpaProver K C
      (true :: q false ++ q true)).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |encryptedDifferenceMass S κ L ℓ first prep a b (q false) -
      encryptedDifferenceMass S κ L ℓ first prep a b (q true)| ≤ 4 * η := by
  have h := (forgottenDifferencePacketTest first hIn prep a b).encryptedPacketValue_hiding S κ L ℓ K C
    q hLen hCap σ η hSize hSecure
  rw [encryptedDifferenceMass_eq, encryptedDifferenceMass_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  linarith

end QSampVerif
