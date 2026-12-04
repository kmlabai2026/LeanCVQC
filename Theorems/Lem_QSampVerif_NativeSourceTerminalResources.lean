import Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalCircuit

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate

private theorem sourceTerminalCut_size_le (P : Prover) (i : ℕ) :
    let step := markedOriginalStep P i
    P.n+numInstr step.circ+step.outW.length ≤ P.size := by
  intro step
  let cost (s : RoundStep P.n) := s.inW.length+numInstr s.circ+s.outW.length
  change P.n+numInstr step.circ+step.outW.length ≤ P.n+(P.steps.map cost).sum
  by_cases hi : i < P.steps.length
  · have hStep : step = P.steps[i] := by simp only [step,markedOriginalStep,List.getElem?_eq_getElem hi,Option.getD_some]
    have hCost : cost step ≤ (P.steps.map cost).sum := by
      rw [hStep]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨P.steps[i],List.getElem_mem hi,rfl⟩)
    have hActual : numInstr step.circ+step.outW.length ≤ cost step := by dsimp only [cost]; omega
    simpa only [Nat.add_assoc] using Nat.add_le_add_left (hActual.trans hCost) P.n
  · simp only [step,markedOriginalStep,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
    change P.n+0+0 ≤ P.n+(P.steps.map cost).sum
    omega

private theorem sourceTerminalRemaining_size_le (P : Prover) (start rounds : ℕ) :
    (boundedRelativeProver P start rounds).size ≤ P.size := by
  let cost (s : RoundStep P.n) := s.inW.length+numInstr s.circ+s.outW.length
  let costs := P.steps.map cost
  change P.n+(((P.steps.drop start).take rounds).map cost).sum ≤ P.n+costs.sum
  rw [List.map_take,List.map_drop]
  have hTake : ((costs.drop start).take rounds).sum ≤ (costs.drop start).sum := by
    have h := congrArg List.sum (List.take_append_drop rounds (costs.drop start))
    rw [List.sum_append] at h
    omega
  have hDrop : (costs.drop start).sum ≤ costs.sum := by
    have h := congrArg List.sum (List.take_append_drop start costs)
    rw [List.sum_append] at h
    omega
  exact Nat.add_le_add_left (hTake.trans hDrop) _

/-- One polynomial bounds all numeric inputs needed by the actual
terminal compiler, including the protected Bell header and suffix input. -/
theorem nativeSourceTerminalInputs_polynomial :
    ∃ p : Polynomial ℕ, ∀ {S : QFHEScheme} {κ L bits cap size : ℕ}
      (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits)
      (P : Prover) (D : QDistinguisher) (x later : Str) (C₀ d K N side stop after B : ℕ) [NeZero side]
      (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin size),
      max (max (max (max P.size D.size) cap) after) size ≤ B →
      max (max (max C₀ d) (max K N)) side ≤ B →
      max (max x.length later.length) (rspAttemptCoinWidth S κ L bits) ≤ B →
      let Q := boundedRelativeProver P (stop+1) after
      let step := markedOriginalStep P stop
      let raw := nativeSourceBellRawTemplate (packetWire size step.outW.length) cap
      let input := nativeSourceLoggedBellGuardTemplate C₀ d K side N request
        (fun i j => coreWire size step.outW.length (label i j)) raw
      B ≤ p.eval B ∧ input.length ≤ p.eval B ∧ size+step.outW.length ≤ p.eval B ∧
        P.n+numInstr step.circ+step.outW.length ≤ p.eval B ∧ Q.size ≤ p.eval B ∧ D.size ≤ p.eval B ∧ after ≤ p.eval B ∧
        cap ≤ p.eval B ∧ nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ p.eval B := by
  let X : Polynomial ℕ := Polynomial.X
  let table := 5^9*2^9
  let row := 8*X+5
  let guard := 100*(6*X+667*(X*X)+1)
  let suffix := 2*X+4*(2*X+2*Polynomial.C table*row+1+163*X+row*X+X)+14
  let p := 2*X+guard+suffix
  refine ⟨p,?_⟩
  intro S κ L bits cap size A seed P D x later C₀ d K N side stop after B hSide request label hResources hPublic hEncoded
    Q step raw input
  let _ : NeZero side := hSide
  have hp : P.size ≤ B := by omega
  have hCap : cap ≤ B := by omega
  have hs : P.n+numInstr step.circ+step.outW.length ≤ B := (sourceTerminalCut_size_le P stop).trans hp
  have hSub : Q.size ≤ B := (sourceTerminalRemaining_size_le P (stop+1) after).trans hp
  have hRaw : raw.length ≤ cap := by
    unfold raw nativeSourceBellRawTemplate
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have hCounts := (max_le_iff.mp (max_le_iff.mp hPublic).1)
  have hC₀ := (max_le_iff.mp hCounts.1).1
  have hd := (max_le_iff.mp hCounts.1).2
  have hK := (max_le_iff.mp hCounts.2).1
  have hN := (max_le_iff.mp hCounts.2).2
  have hSideBound := (max_le_iff.mp hPublic).2
  have hSquare : side*side ≤ B*B := Nat.mul_le_mul hSideBound hSideBound
  have hGuard : input.length ≤ guard.eval B := by
    have h := nativeSourceLoggedBellGuardTemplate_length_le C₀ d K side N request
      (fun i j => coreWire size step.outW.length (label i j)) raw
    change input.length ≤ _ at h
    simp only [guard,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
    omega
  let sizeRow := rspAttemptCoinWidth S κ L bits+cap
  have hRow : 4*sizeRow+5 ≤ 8*B+5 := by unfold sizeRow; omega
  have hTable := Nat.mul_le_mul_left table hRow
  have hPadding : (4*sizeRow+5)*N ≤ (8*B+5)*B := Nat.mul_le_mul hRow hN
  have hx := (max_le_iff.mp (max_le_iff.mp hEncoded).1).1
  have hLater := (max_le_iff.mp (max_le_iff.mp hEncoded).1).2
  have hSuffix : nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ suffix.eval B := by
    have h := nativeSourceSuffixInputLength_le A seed x later K N request Q step.outW.length
    change _ ≤ 2*cap+4*(x.length+later.length+2*(table*(4*sizeRow+5))+1+163*K+(4*sizeRow+5)*N+cap)+14 at h
    simp only [suffix,row,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_one]
    omega
  simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

end QSampVerif.HNTest.NativeLabel
