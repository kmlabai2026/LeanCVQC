import Theorems.Lem_QSampVerif_HNNativeDephasingReadout

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFiniteChoice
open scoped Matrix

/-- The literal native CPA experiment for one step of the dephasing comparison. -/
def nativeDephasingPacket {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (i : Fin 3) (insert : Bool) :=
  nativeEventPacketTest first prep (regularTagInputWire n) (nativeDephasingReadoutWord B anchor i insert c) answer


/-- Explicit adversary bound for the fixed nine-coordinate source. -/
def nativeDephasingPacketSize {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (c : Layered (regularTagWidth n)) (K N replyLen : ℕ) : ℕ :=
  2 * (regularTagWidth n + first.outW.length + NativePacket.width K N first.inW.length + replyLen) +
    2 * (K + N) + replyLen + numInstr prep + first.outW.length +
    (numInstr c + (58 + 152 ^ 58 * (6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3) + 3) +
      parityFactorBudget B + 4) +
    ((K + 1) * (N + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ) + 1

theorem nativeDephasingPacket_size_le {n : ℕ} (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) (i : Fin 3) (insert : Bool)
    (K N : ℕ) (reply : Str) :
    ((nativeDephasingPacket first B prep anchor c answer i insert).cpaProver K N reply).size ≤
      nativeDephasingPacketSize first B prep c K N reply.length := by
  let m := regularTagWidth n
  let e := regularTagInputWire n
  let out := first.outW.map e
  let C := nativeDephasingReadoutWord B anchor i insert c
  let T := nativeDephasingPacket first B prep anchor c answer i insert
  have hIn : T.first.inW.length = first.inW.length := by
    change ((first.inW.map e).map (coreWire m out.length)).length = _
    simp
  have hOut : out.length = first.outW.length := List.length_map _
  have hWidth : T.proverSize K N reply = m + first.outW.length + NativePacket.width K N first.inW.length + reply.length := by
    change m + out.length + NativePacket.width K N T.first.inW.length + reply.length = _
    rw [hOut, hIn]
  have hPrep : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hCirc : numInstr T.first.circ = numInstr first.circ :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hLoad : responseLoadCost T.first.inW = responseLoadCost first.inW :=
    (responseLoadCost_map _ _).trans (responseLoadCost_map _ _)
  have hEffect : numInstr T.effect ≤ first.outW.length + numInstr C := by
    change numInstr (NativeForgottenReport.runWithForgottenReport out C) ≤ _
    have hApp {p : ℕ} (a b : Layered p) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
    rw [NativeForgottenReport.runWithForgottenReport, hApp, NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right ((NativeForgottenReport.copyReport_gate_count out).trans_eq hOut) _
  have hWord := nativeDephasingReadoutWord_size B anchor c i insert
  have hDilation := flaggedPauliDilation_size B anchor
  change numInstr C ≤ _ at hWord
  have hResp : numInstr (responseAny T.first K N) ≤
      (K + 1) * (N + 1) * (first.inW.length * 1902058) + responseLoadCost first.inW + numInstr first.circ :=
    (responseAny_numInstr_le T.first K N).trans_eq (by rw [hIn, hCirc, hLoad])
  have h := T.cpaProver_size_le K N reply
  rw [hWidth, hPrep] at h
  change (T.cpaProver K N reply).size ≤ _
  unfold nativeDephasingPacketSize
  omega
/-- Native instance of HN Lemma 4.31 on the checked signed regular dilation.
The continuation may use all allocated wires and fixes just the acceptance bit.
The CPA bounds are requested at the actual sizes of the six compiled programs. -/
theorem nativeSourceFlagDephasing_of_indcpa {n : ℕ}
    (S : QFHEScheme) (κ L bits K N : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η σ ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hBudget : (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ ηDet) :
    let D := dephasingInputDetectors B anchor 0 (nativeSignedDetector c answer)
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  apply sourceSignedDephasing_of_indcpa S κ L bits K N first B prep decode ε η σ ηDet hε hη hChsh hScore hHide hComb
    wire hOut q hFit anchor 0 (nativeSignedDetector c answer) (nativeSignedDetector_contracts c answer)
    (regularTagInputWire n) (fun i b => nativeDephasingReadoutWord B anchor i b c) (fun _ _ => answer)
    (nativeDephasingReadoutWord_value B anchor c answer) hCap _ hSecure
  intro i b q₀ q₁ h₀ h₁
  let reply := true :: q₀.fixedCode (Question.frameWidth 9) ++ q₁.fixedCode (Question.frameWidth 9)
  have hLen : reply.length = 2 * Question.frameWidth 9 + 1 := by
    unfold reply
    simp only [List.length_cons, List.length_append, sourceQuestion_frame_length q₀ h₀, sourceQuestion_frame_length q₁ h₁]
    omega
  have h := nativeDephasingPacket_size_le first B prep anchor c answer i b K N reply
  rw [hLen] at h
  exact (show (((nativeDephasingPacket first B prep anchor c answer i b).cpaProver K N reply).size : ℝ) ≤
    (nativeDephasingPacketSize first B prep c K N (2 * Question.frameWidth 9 + 1) : ℝ) by exact_mod_cast h).trans hBudget

end QSampVerif.HNTest
