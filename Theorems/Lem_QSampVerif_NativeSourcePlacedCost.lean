import Theorems.Lem_QSampVerif_NativeSourceFixedAdviceComparison
import Theorems.Lem_QSampVerif_NativeSourceTapeSubexponential
import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedCut

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket

private theorem nativeSourceCircuit_size_append {n : ℕ} (C W : Layered n) :
    numInstr (C++W) = numInstr C+numInstr W := by simp [numInstr]

/-- The chronological circuit pays for each local native operation
once, independently of the number of its possible raw replies. -/
theorem nativeSourceOrderedCalls_cost {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i, Fin (width i) ↪ Fin tape) :
    numInstr ((List.ofFn fun i => (T i).placed (chart i.succ) (slot i)).flatMap NativeSourceRecordedStage.circuit) =
      ∑ i, numInstr (T i).circuit := by
  have hFlat (ss : List (NativeSourceRecordedStage m tape)) :
      numInstr (ss.flatMap NativeSourceRecordedStage.circuit) = (ss.map fun st => numInstr st.circuit).sum := by
    induction ss with
    | nil => rfl
    | cons s ss ih => rw [List.flatMap_cons,nativeSourceCircuit_size_append,ih,List.map_cons,List.sum_cons]
  rw [hFlat,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  change numInstr (Steane.embedCircuit _ (Steane.embedCircuit _ (T i).circuit)) = _
  simp only [NativeRoutedLookup.embedCircuit_numInstr]

/-- The literal conjunction of all protected checks contributes
polynomial overhead to the actual selected QFHE experiment. -/
theorem nativeSourceGuardedExperiment_cost_polynomial : ∃ p : Polynomial ℕ,
    ∀ (T : NativeSourceGuardedExperiment) (K C M : ℕ) (word : PublicSourceResidualWord),
      T.ambient+T.tests.length+T.first.inW.length+T.first.outW.length+numInstr T.first.circ+
        numInstr T.prepare+numInstr (T.afterReply word) ≤ M → K ≤ M → C ≤ M →
      T.cost K C word ≤ p.eval M := by
  obtain ⟨p,hP⟩ := nativePlacedSourceBudget_polynomial
  let X : Polynomial ℕ := Polynomial.X
  let head := X+Polynomial.C 5+2+35*(126*(X+1)+92)
  refine ⟨p.comp head,?_⟩
  intro T K C M word hSize hK hC
  let e := coreWire T.ambient (3+(T.tests.length+2))
  let sink := (nativeSourceAcceptanceLayout T.tests).target
  let flag := (2+35*(126*(T.tests.length+1)+92))
  let bound := head.eval M
  have hEval : bound = M+5+2+35*(126*(M+1)+92) := by simp [bound,head,X]
  have hM : M ≤ bound := by rw [hEval]; omega
  have hSize' : T.ambient+(3+(T.tests.length+2))+T.first.inW.length+T.first.outW.length+
      numInstr T.first.circ+numInstr T.prepare+(numInstr (T.afterReply word)+flag) ≤ bound := by
    have hTests : T.tests.length ≤ M := by omega
    dsimp only [flag]
    rw [hEval]
    omega
  have h := hP T.first T.prepare (T.core.trans e) sink K C (numInstr (T.afterReply word)+flag) bound
    hSize' (hK.trans hM) (hC.trans hM)
  rw [Polynomial.eval_comp]
  unfold NativeSourceGuardedExperiment.cost
  dsimp only [e,sink,flag,bound] at h
  simpa only [Nat.add_assoc] using h

end QSampVerif.HNTest.NativeLabel
