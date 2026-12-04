import Theorems.Lem_QSampVerif_NativeSourceOrderedBudget
import Theorems.Lem_QSampVerif_NativeSourceRetainedCutExperiment

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

/-- The complete fixed selected source circuit has polynomial size in
the original attempt count, physical workspace, original reply
sizes, and the largest single compiled program. -/
theorem nativeSourceRetainedCut_budget_polynomial :
    ∃ p : Polynomial ℕ, ∀ {N n final tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
      (slot : ∀ i, Fin (width i) ↪ Fin tape) (cut : Fin N)
      (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin n)
      (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final)
      (chart : Fin (regularTagWidth n) ↪ Fin final) (a : Qubits tape)
      (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
      (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (terminal : Layered (final+tape)) (tests : List (Fin (final+tape) × Bool))
      (K C budget : ℕ) (word : PublicSourceResidualWord),
      let stage := reentryResponseStep next anchor []
      let prep := nativeSourceTapeOrderedPrefix live width T slot cut early a
      let ss := List.ofFn fun i => (T i).placed (late i.succ) (slot i)
      let tail := (ss.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ terminal
      let E := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail tests
      (∀ i, numInstr (T i).circuit ≤ budget) →
      N ≤ budget → final+tape ≤ budget → tests.length ≤ budget →
      first.inW.length+numInstr first.circ+first.outW.length ≤ budget →
      numInstr (nativeMarkedExtraction next anchor)+regularTagWidth n+numInstr stage.circ+stage.outW.length ≤ budget →
      numInstr terminal ≤ budget → K ≤ budget → C ≤ budget →
      E.cost K C word ≤ p.eval budget := by
  obtain ⟨q,hQ⟩ := nativeSourceGuardedExperiment_cost_polynomial
  let X : Polynomial ℕ := Polynomial.X
  let poly := 2*X^2+7*X+49000
  refine ⟨q.comp poly,?_⟩
  intro N n final tape live width T slot cut early late chart a first next anchor axes firstRaw answer secondRaw terminal tests K C budget word
    stage prep ss tail E hLocal hN hArena hChecks hFirst hNext hFinish hK hC
  let b := poly.eval budget
  have hB : b = 2*budget^2+7*budget+49000 := by simp [b,poly,X]
  have hPrep₀ := nativeSourceOrderedPrefix_size_le live width T slot cut early a budget hLocal
  have hTail₀ := nativeSourceOrderedSuffix_size_le live width T slot cut late terminal budget hLocal
  have hPrep : numInstr prep ≤ budget+budget^2 := by
    have hCount := Nat.mul_le_mul_right budget (cut.isLt.le.trans hN)
    change numInstr prep ≤ tape+cut.val*budget at hPrep₀
    rw [pow_two]
    omega
  have hTail : numInstr tail ≤ budget^2+budget := by
    have hCount := Nat.mul_le_mul_right budget ((Nat.sub_le N (cut.val+1)).trans hN)
    change numInstr tail ≤ (N-(cut.val+1))*budget+numInstr terminal at hTail₀
    rw [pow_two]
    omega
  have hAfter := nativeSourceRetainedCutExperiment_body_size chart first next prep anchor axes firstRaw answer secondRaw tail tests word
  have hSize :
      E.ambient+E.tests.length+E.first.inW.length+E.first.outW.length+numInstr E.first.circ+
        numInstr E.prepare+numInstr (E.afterReply word) ≤ b := by
    unfold E nativeSourceRetainedCutExperiment
    dsimp only [placeSourceRound]
    simp only [List.length_map,NativeRoutedLookup.embedCircuit_numInstr]
    change numInstr (E.afterReply word) ≤ first.outW.length+numInstr (nativeMarkedExtraction next anchor)+48904+18+
      regularTagWidth n+numInstr stage.circ+stage.outW.length+numInstr tail at hAfter
    change final+tape+tests.length+first.inW.length+first.outW.length+numInstr first.circ+numInstr prep+
      numInstr (E.afterReply word) ≤ b
    rw [hB]
    omega
  have hCap : budget ≤ b := by rw [hB]; omega
  rw [Polynomial.eval_comp]
  exact hQ E K C b word hSize (hK.trans hCap) (hC.trans hCap)

end QSampVerif.HNTest.NativeLabel
