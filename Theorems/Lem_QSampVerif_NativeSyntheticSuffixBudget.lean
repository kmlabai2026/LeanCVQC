import Theorems.Lem_QSampVerif_RSPSyntheticTerminalArena
import Theorems.Lem_QSampVerif_NativeBoundedStackBudget

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.SyntheticSuffixData

open QAlgorithms QAlgorithms.Complexity Turing
open NativeFixedTranscript BoundedStackExecution E261Clock AdaptiveArena
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- One pair of fixed polynomials bounds the complete native arena and
all its gates as a function of the public input, prover, and horizon
budgets. The controller machines remain independent of these budgets. -/
theorem suffixBudget_polynomial {clipped output : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id clipped) [∀ k, Fintype (M.tm.Γ k)]
    (F : TM2ComputableInPolyTime (id : Str → Str) id output) [∀ k, Fintype (F.tm.Γ k)] :
    ∃ wires gates : Polynomial ℕ, ∀ {header : ℕ} (A : SyntheticSuffixData header) (P : Prover)
      (D : QDistinguisher) (rounds N : ℕ), P.steps.length ≤ rounds →
      header ≤ N → P.size ≤ N → D.size ≤ N → rounds ≤ N → A.messageCap ≤ N → (A.stageInput P 0).length ≤ N →
      let cap := A.stackCapacity P M rounds
      let t := A.stackTime P M rounds
      let tF := F.time.eval (A.inputBudget P rounds)
      let capF := A.inputBudget P rounds+tF*pushMax F.tm.m+D.inW.length+1
      let wF := Padded.width F.toTM2ComputableAux capF tF
      let block := Padded.width M.toTM2ComputableAux cap t+(P.size+4+wF)
      D.n+(P.n+tapeWidth P header block)+1 ≤ wires.eval N ∧
      rounds*stageGateBound P cap (numInstr (Padded.circuit M.toTM2ComputableAux cap t))+
        (4*capF+numInstr (Padded.circuit F.toTM2ComputableAux capF tF))+
        D.inW.length+numInstr D.circ+37 ≤ gates.eval N := by
  obtain ⟨MW,MG,hM⟩ := Padded.boundedCircuit_polynomials M
  obtain ⟨FW,FG,hF⟩ := Padded.boundedCircuit_polynomials F
  let X : Polynomial ℕ := Polynomial.X
  let B := X+4*(X*(2*X+2))
  let TM := M.time.comp B
  let TF := F.time.comp B
  let CM := B+TM*Polynomial.C (pushMax M.tm.m)+X+1
  let CF := B+TF*Polynomial.C (pushMax F.tm.m)+X+1
  let largest := CM+CF+TM+TF
  let blk := MW.comp largest+(X+4+FW.comp largest)
  let wires := X+(X+(X+X+(X+1)*blk))+1
  let gates := X*(4*largest+MG.comp largest+X*(3+35*(126*(X+1)+92))+X)+
    (4*largest+FG.comp largest)+X+X+37
  refine ⟨wires,gates,?_⟩
  intro header A P D rounds N hHorizon hHeader hP hD hRound hMsg hInput cap t tF capF wF block
  have hDn : D.n ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hDin : D.inW.length ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hDg : numInstr D.circ ≤ N := (by unfold QDistinguisher.size at hD; omega)
  have hPn : P.n ≤ N := (by unfold Prover.size at hP; omega)
  have hb : A.inputBudget P rounds ≤ B.eval N := by
    simp only [B,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    unfold inputBudget
    gcongr
  have ht : t ≤ TM.eval N := by
    simpa only [t,stackTime,TM,Polynomial.eval_comp] using time_monotone M.time hb
  have htF : tF ≤ TF.eval N := by
    simpa only [tF,TF,Polynomial.eval_comp] using time_monotone F.time hb
  have hcap : cap ≤ CM.eval N := by
    change A.inputBudget P rounds+t*pushMax M.tm.m+P.size+1 ≤ _
    simp only [CM,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  have hcapF : capF ≤ CF.eval N := by
    change A.inputBudget P rounds+tF*pushMax F.tm.m+D.inW.length+1 ≤ _
    simp only [CF,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  let L := largest.eval N
  have hL : L = CM.eval N+CF.eval N+TM.eval N+TF.eval N := by simp only [L,largest,Polynomial.eval_add]
  have hMWidth := (hM L cap t (by omega) (by omega)).1
  have hMGates := (hM L cap t (by omega) (by omega)).2
  have hFWidth := (hF L capF tF (by omega) (by omega)).1
  have hFGates := (hF L capF tF (by omega) (by omega)).2
  have hBlk : block ≤ blk.eval N := by
    change Padded.width M.toTM2ComputableAux cap t+(P.size+4+Padded.width F.toTM2ComputableAux capF tF) ≤ _
    simp only [blk,X,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_comp]
    change _ ≤ MW.eval L+(N+4+FW.eval L)
    gcongr
  constructor
  · have hTape := scheduledSuffix_tape_le (header := header) P rounds block hHorizon
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left hTape P.n) D.n) 1).trans ?_
    simp only [wires,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one]
    gcongr
  · simp only [gates,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    change rounds*(4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap t)+P.size*(3+35*(126*(P.size+1)+92))+P.size)+
      (4*capF+numInstr (Padded.circuit F.toTM2ComputableAux capF tF))+D.inW.length+numInstr D.circ+37 ≤
      N*(4*L+MG.eval L+N*(3+35*(126*(N+1)+92))+N)+(4*L+FG.eval L)+N+N+37
    have hcapL : cap ≤ L := by omega
    have hcapFL : capF ≤ L := by omega
    gcongr

end QSampVerif.HNTest.SyntheticSuffixData
