import Theorems.Lem_QSampVerif_NativePublicReplyInstrument
import Theorems.Lem_QSampVerif_NativePublicSourceResidual
import Theorems.Lem_QSampVerif_NativeSourceDeferredPhaseGuard

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- The encrypted comparison on the full placed source chart includes
all preparation gates, earlier protected histories, the original
challenged response, and the physical transcript-aware continuation. -/
noncomputable def nativePlacedSourceWordValue {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : PublicSourceResidualWord → Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ e : Qubits (S.encCoins κ (Question.frameWidth 9)),
      nativePublicSourceBranchValue first prep core sink K C (body word) answer keys.2
        (S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn e))

/-- The polynomial comparison budget on the actual live chart depends
on circuit gates and protected wire counts. The raw report contributes
one copy gate per measured position. -/
theorem nativePlacedSourceAdversary_size_le {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (sink : Fin m) (K C : ℕ)
    (body : Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C)) (p q : Question 9)
    (hp : p.jointSize ≤ 3) (hq : q.jointSize ≤ 3) :
    let T := nativePublicSourceBase first prep core sink
    let reply := true :: p.fixedCode (Question.frameWidth 9) ++ q.fixedCode (Question.frameWidth 9)
    (T.publicCpaProver K C (publicReplyContinuation (first.outW.map core) body) answer reply).size ≤
      2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
      numInstr body+first.outW.length+numInstr (responseAny T.first K C)+1 := by
  intro T reply
  let out := first.outW.map core
  let cont := publicReplyContinuation out body
  have hPrep : numInstr T.prepare = numInstr prep :=
    (NativeRoutedLookup.embedCircuit_numInstr _ _).trans (NativeRoutedLookup.embedCircuit_numInstr _ _)
  have hReply : reply.length = 1+2*Question.frameWidth 9 := by
    simp only [reply,List.length_cons,List.length_append,sourceQuestion_frame_length _ hp,sourceQuestion_frame_length _ hq]
    omega
  have hCont : numInstr cont ≤ first.outW.length+numInstr body := by
    have hAppend {d : ℕ} (a b : Layered d) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    let copy : Layered (T.dataSize K C) := Steane.embedCircuit (coreWire (m+out.length) (T.packetSize K C))
      (copyReport (Function.Embedding.refl _) out)
    change numInstr (copy ++ body) ≤ _
    rw [hAppend,show numInstr copy = numInstr (copyReport (Function.Embedding.refl _) out) from
      NativeRoutedLookup.embedCircuit_numInstr _ _]
    have h := copyReport_numInstr_le (Function.Embedding.refl _) out
    simpa only [out,List.length_map] using Nat.add_le_add_right h (numInstr body)
  have hSize := T.publicCpaProver_size_le K C cont answer reply
  change _ ≤ 2*(T.dataSize K C+reply.length)+2*(K+C)+reply.length+
    numInstr T.prepare+numInstr cont+numInstr (responseAny T.first K C)+1 at hSize
  change (T.publicCpaProver K C cont answer reply).size ≤ _
  omega

/-- Each signed word compares the same placed continuation for the two
messages. Summing over the raw histories is inside that single IND-CPA
experiment, including when earlier phase guards are deferred. -/
theorem nativePlacedSourceResidual_abs_le {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m) (sink : Fin m)
    (body : PublicSourceResidualWord → Layered ((nativePublicSourceBase first prep core sink).dataSize K C))
    (answer : Fin ((nativePublicSourceBase first prep core sink).dataSize K C))
    (axes : SourceAxisRequest) (reference : Question 9) (hRef : reference.jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ word, let T := nativePublicSourceBase first prep core sink
      (2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
        numInstr (body word)+first.outW.length+numInstr (responseAny T.first K C)+1 : ℕ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtected : ∀ word l, l ∈ body word → ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ r : Fin (first.outW.map core).length,
        coreWire (m+(first.outW.map core).length)
          ((nativePublicSourceBase first prep core sink).packetSize K C)
          (packetWire m (first.outW.map core).length r) ≠ j) :
    |publicSourceResidualScore (nativePlacedSourceWordValue S κ L K C first prep core sink body answer) axes reference| ≤ 20*η := by
  apply publicSourceResidualScore_abs_le _ axes reference η hRef
  intro w p q hp hq
  let select (b : Bool) := if b then q else p
  have hSelect (b : Bool) : (select b).jointSize ≤ 3 := by cases b <;> assumption
  have hFits (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((select b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C :=
    hCap g e _ (sourceQuestion_frame_length (select b) (hSelect b))
  have hA := nativePlacedSourceAdversary_size_le first prep core sink K C (body w) answer p q hp hq
  let T := nativePublicSourceBase first prep core sink
  let bound := 2*T.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
    numInstr (body w)+first.outW.length+numInstr (responseAny T.first K C)+1
  have hReal : ((T.publicCpaProver K C (publicReplyContinuation (first.outW.map core) (body w)) answer
      (true :: p.fixedCode (Question.frameWidth 9) ++ q.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ bound := by
    exact_mod_cast hA
  exact nativePublicSourceBranchValue_hiding S κ L K C first prep core sink (body w) answer select hSelect σ η hFits
    (hReal.trans (hSize w)) hSecure (hProtected w)

end QSampVerif.HNTest.NativeLabel
