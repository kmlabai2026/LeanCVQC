import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPath
import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetRoundSchedule

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TrapCode HNTest.NativeMeasurement
open scoped BigOperators Classical

/-- Logical state of the literal compiled word at each completed gate. -/
noncomputable def targetLogicalStateAt (lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    QState (ambientWidth C.n (targetTicketBits lam C)) :=
  fun x => (RealInstr.run ((compiledTargetWord lam C).take i) (fun _ => false) x : ℂ)

theorem targetLogicalStateAt_zero (lam : ℕ) (C : TargetCircuit) :
    targetLogicalStateAt lam C 0 = zeroState (ambientWidth C.n (targetTicketBits lam C)) := by
  funext x
  by_cases hx : x = fun _ => false <;> simp [targetLogicalStateAt,RealInstr.run,zeroState,hx]

theorem targetLogicalStateAt_succ (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length) (x : Qubits _) :
    targetLogicalStateAt lam C (i.val+1) x =
      logicalInstruction (compiledTargetWord lam C)[i] (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b) x () := by
  unfold targetLogicalStateAt
  rw [logicalInstruction_real,List.take_succ_eq_append_getElem i.isLt]
  simp only [RealInstr.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem targetLogicalStateAt_weight (lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    bornWeight (targetLogicalStateAt lam C i) = 1 := by
  let word := (compiledTargetWord lam C).take i
  let n := ambientWidth C.n (targetTicketBits lam C)
  let initial (x : Qubits n) : ℝ := if x = (fun _ => false) then 1 else 0
  have hNorm (w : List (RealInstr n)) (ψ : Qubits n → ℝ) :
      (∑ x, (w.foldl (fun u g => g.apply u) ψ x)^2) = ∑ x, (ψ x)^2 := by
    induction w generalizing ψ with
    | nil => rfl
    | cons g tail ih => exact (ih (g.apply ψ)).trans (RealInstr.sum_sq_apply g ψ)
  unfold bornWeight targetLogicalStateAt RealInstr.run
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (∑ x, (word.foldl (fun u g => g.apply u) initial x)^2) = 1
  rw [hNorm]
  simp [initial]

theorem targetLogicalStateAt_end (lam : ℕ) (C : TargetCircuit) (x : Qubits _) :
    targetLogicalStateAt lam C (compiledTargetWord lam C).length x =
      (RealInstr.run (compiledTargetWord lam C) (fun _ => false) x : ℂ) := by
  simp only [targetLogicalStateAt,List.take_length]

/-- A lower bound containing the full compiled law verifies every output
of the actual fixed-tape continuation, including its rejection atom. -/
theorem targetContinuation_eq_of_lower (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start remaining : ℕ) (past : Transcript) (ψ : QState P.n)
    (hLower : ∀ sample : Str, bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
      runFrom (adaptiveParty next output) P (some sample) start remaining past ψ) :
    ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample start remaining past ψ =
      bornWeight ψ * compiledTargetLaw lam C sample := by
  let expected (z : Option Str) := bornWeight ψ * compiledTargetLaw lam C z
  let actual (z : Option Str) := runFrom (adaptiveParty next output) P z start remaining past ψ
  have hExpected : HasSum expected (bornWeight ψ) := by
    have h := hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
    rw [compiledTargetLaw_none,add_zero] at h
    simpa only [mul_one] using h.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := runFrom_hasSum _ _ _ _ _ _
  have hLe : expected ≤ actual := by
    intro z
    cases z with
    | none =>
      change bornWeight ψ * compiledTargetLaw lam C none ≤ _
      rw [compiledTargetLaw_none,mul_zero]
      exact runFrom_nonneg _ _ _ _ _ _ _
    | some s => exact hLower s
  intro z
  change actual z = expected z
  apply le_antisymm _ (hLe z)
  by_contra! h
  have hSum := Summable.tsum_lt_tsum hLe h hExpected.summable hActual.summable
  rw [hExpected.tsum_eq,hActual.tsum_eq] at hSum
  exact lt_irrefl _ hSum

/-- Compose the literal target commands at their actual gate boundaries.
The supplied invariant only needs to cover branches carrying the full
incoming mass. At the terminal boundary it certifies the fixed padded
readout law. This result holds for the original fixed-tape verifier and
prover and arbitrary previously accumulated states and history. -/
theorem targetContinuation_compiledLaw (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ)
    (Good : Fin ((compiledTargetWord lam C).length+1) → Transcript → QState P.n → Prop) :
    let atGate (i : Fin ((compiledTargetWord lam C).length+1)) := start+targetReadGateStart lam C i.val
    (∀ (i : Fin (compiledTargetWord lam C).length) past ψ, Good i.castSucc past ψ →
      let cut := atGate i.castSucc
      let count := atGate i.succ-cut
      bornWeight ψ ≤ ∑ path : Path P cut count,
        let leaf := adaptivePath P next cut count path past ψ
        if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0) →
    (∀ past ψ, Good (Fin.last (compiledTargetWord lam C).length) past ψ → ∀ sample : Str,
      bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
        runFrom (adaptiveParty next output) P (some sample) (start+targetReadGateStart lam C (compiledTargetWord lam C).length)
          (targetTerminalWires lam C).length past ψ) →
    ∀ past ψ, Good 0 past ψ → ∀ sample : Option Str,
      runFrom (adaptiveParty next output) P sample start (targetReadRounds lam C).length past ψ =
        bornWeight ψ * compiledTargetLaw lam C sample := by
  intro atGate hGate hTerminal past ψ hGood
  let stop := start+(targetReadRounds lam C).length
  refine targetContinuation_eq_of_lower P next output lam C start _ past ψ ?_
  have hStop (i : Fin ((compiledTargetWord lam C).length+1)) : atGate i ≤ stop := by
    have h := targetReadGateStart_mono lam C (Nat.lt_succ_iff.mp i.isLt)
    unfold atGate stop
    rw [targetReadRounds_length_eq]
    omega
  have hInd (i : Fin ((compiledTargetWord lam C).length+1)) (past : Transcript) (ψ : QState P.n)
      (h : Good i past ψ) (sample : Str) : bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
        runFrom (adaptiveParty next output) P (some sample) (atGate i) (stop-atGate i) past ψ := by
    induction i using Fin.reverseInduction generalizing past ψ with
    | last =>
      have hLen : stop-atGate (Fin.last (compiledTargetWord lam C).length) = (targetTerminalWires lam C).length := by
        dsimp only [stop,atGate,Fin.val_last]
        rw [targetReadRounds_length_eq]
        omega
      rw [hLen]
      exact hTerminal past ψ h sample
    | cast i ih =>
      let cut := atGate i.castSucc
      let count := atGate i.succ-cut
      let rem := stop-atGate i.succ
      have hLe : cut ≤ atGate i.succ :=
        Nat.add_le_add_left (targetReadGateStart_mono lam C (Nat.le_succ i.val)) _
      have hNext : cut+count = atGate i.succ := Nat.add_sub_of_le hLe
      have hRemaining : stop-atGate i.castSucc = count+rem := by
        have hFit := hStop i.succ
        dsimp only [count,rem,cut]
        omega
      rw [hRemaining,runFrom_adaptive_splice]
      calc
        _ ≤ (∑ path : Path P cut count,
            let leaf := adaptivePath P next cut count path past ψ
            if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0) * compiledTargetLaw lam C (some sample) :=
          mul_le_mul_of_nonneg_right (hGate i past ψ h) (compiledTargetLaw_nonneg lam C _)
        _ ≤ _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro path _
          let leaf := adaptivePath P next cut count path past ψ
          change (if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0)*compiledTargetLaw lam C (some sample) ≤
            runFrom (adaptiveParty next output) P (some sample) (cut+count) rem leaf.1 leaf.2
          rw [hNext]
          by_cases hLeaf : Good i.succ leaf.1 leaf.2
          · rw [if_pos hLeaf]
            exact ih leaf.1 leaf.2 hLeaf
          · rw [if_neg hLeaf,zero_mul]
            exact runFrom_nonneg _ _ _ _ _ _ _
  have hZero : atGate 0 = start := Nat.add_zero start
  simpa only [hZero,stop,Nat.add_sub_cancel_left] using hInd 0 past ψ hGood

end QSampVerif
