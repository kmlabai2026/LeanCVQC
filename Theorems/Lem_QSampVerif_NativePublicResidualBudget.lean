import Theorems.Lem_QSampVerif_NativePublicSourceResidual
import Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler
import Theorems.Lem_QSampVerif_HNNativeTwirlSubexponential

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript

private theorem append_numInstr {n : ℕ} (u v : Layered n) : numInstr (u++v) = numInstr u+numInstr v :=
  by simp [numInstr]

/-- A fixed local residual word uses a uniform number of native gates,
including phase randomization and dephasing of the reconstructed report. -/
theorem PublicSourceResidualWord.circuit_size_le {n : ℕ} (axes : SourceAxisRequest) (w : PublicSourceResidualWord) :
    numInstr (w.circuit n axes) ≤ 48904 := by
  cases w with
  | reconstruct phase =>
    change numInstr (classicalReconstructionWord axes phase ([] : Layered (regularTagWidth n))) ≤ _
    have h := classicalReconstructionWord_size axes phase ([] : Layered (regularTagWidth n))
    simp only [numInstr,List.map_nil,List.sum_nil,Nat.add_zero] at h
    exact h.trans (by decide)
  | twirl i pauli coins phase =>
    change numInstr (nativeTwirlOuterWord n i pauli coins++classicalReconstructionWord axes phase []) ≤ _
    rw [append_numInstr]
    have hTwirl := nativeTwirlOuterWord_size n i pauli coins
    have hReconstruct := classicalReconstructionWord_size axes phase ([] : Layered (regularTagWidth n))
    have hr : numInstr (classicalReconstructionWord axes phase ([] : Layered (regularTagWidth n))) ≤ 48771 := hReconstruct
    omega

/-- The challenge-independent size bound for the selected residual
adversary. All later stages contribute only their actual native gate count. -/
def nativePublicResidualAdversaryBudget {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (K C continuation : ℕ) : ℕ :=
  let T := nativePublicRetainedBase first prep
  2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+
    numInstr T.prepare+numInstr (responseAny T.first K C)+first.outW.length+
    numInstr (flaggedPauliDilation B anchor)+parityFactorBudget B+48936+continuation

set_option backward.isDefEq.respectTransparency false in
/-- The two-round residual CPA adversary's size is bounded by its
sequential continuation budget, original first response, and the explicit
packet, copy, and extraction costs. This includes the original encrypted
query envelope for both choices of challenge. -/
theorem nativePublicResidualAdversary_size_le {n : ℕ} (first B : RoundStep n) (prep : Layered n)
    (anchor : Fin 9) (axes : SourceAxisRequest) (K C : ℕ)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (w : PublicSourceResidualWord) (q p : Question 9) (hQ : q.jointSize ≤ 3) (hP : p.jointSize ≤ 3) :
    (nativePublicResidualAdversary first B prep anchor axes K C body answer w q p).size ≤
      nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) := by
  let T := nativePublicRetainedBase first prep
  let ℓ := Question.frameWidth 9
  let reply := true :: q.fixedCode ℓ++p.fixedCode ℓ
  let out := first.outW.map (regularTagInputWire n)
  let residual := nativePublicResidualBody first B prep anchor axes K C body w
  let cont := publicReplyContinuation out residual
  have hReply : reply.length = 1+2*ℓ := by
    change ((true :: q.fixedCode ℓ)++p.fixedCode ℓ).length = _
    have hq : (q.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length q hQ
    have hp : (p.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length p hP
    rw [List.length_append,List.length_cons,hq,hp]
    omega
  have hExpr : numInstr residual = numInstr (nativeMarkedExtraction B anchor)+numInstr (w.circuit n axes)+numInstr body := by
    unfold residual nativePublicResidualBody publicSourceChartBody
    simp only [append_numInstr,NativeRoutedLookup.embedCircuit_numInstr]
  have hCopy : numInstr cont ≤ first.outW.length+numInstr residual := by
    unfold cont publicReplyContinuation
    simp only [append_numInstr,NativeRoutedLookup.embedCircuit_numInstr]
    have h := copyReport_numInstr_le (Function.Embedding.refl _) out
    simpa only [out,List.length_map] using Nat.add_le_add_right h (numInstr residual)
  have hSize := T.publicCpaProver_size_le K C cont answer reply
  change (nativePublicResidualAdversary first B prep anchor axes K C body answer w q p).size ≤ _ at hSize
  have hExtract := nativeMarkedExtraction_size_le B anchor
  have hResidual := w.circuit_size_le (n := n) axes
  change _ ≤ 2*(T.dataSize K C+reply.length)+2*(K+C)+reply.length+
    numInstr T.prepare+numInstr cont+numInstr (responseAny T.first K C)+1 at hSize
  change _ ≤ 2*T.dataSize K C+2*(K+C)+3*(1+2*ℓ)+numInstr T.prepare+
    numInstr (responseAny T.first K C)+first.outW.length+numInstr (flaggedPauliDilation B anchor)+
    parityFactorBudget B+48936+numInstr body
  omega

/-- All polarized terms use the same bounded
sequential test. The size bound is uniform in the encrypted questions. -/
theorem nativePublicSourceResidual_abs_le_of_budget {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (readout : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hBudget : (nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u) :
    |publicSourceResidualScore
      (nativePublicResidualWordValue S κ L K C first B prep anchor axes body readout) axes reference| ≤ 20 * η := by
  apply nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef body readout σ η hCap
    _ hSecure hProtected
  intro w q p hq hp
  have h := nativePublicResidualAdversary_size_le first B prep anchor axes K C body readout w q p hq hp
  exact (by exact_mod_cast h : ((nativePublicResidualAdversary first B prep anchor axes K C body readout w q p).size : ℝ) ≤
    (nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) : ℝ)).trans hBudget

end QSampVerif.HNTest.NativeLabel
