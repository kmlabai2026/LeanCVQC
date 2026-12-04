import Theorems.Lem_QSampVerif_NativeSourceFormatterResources
import Theorems.Lem_QSampVerif_NativeSourceOriginalRoundCost
import Theorems.Lem_QSampVerif_NativeSourceLoggedPhaseBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open Turing BoundedStackExecution E261Clock
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- All local original source circuit budgets use one polynomial in
the prover size, original retained rank, and formatter input length. -/
theorem nativeSourceCompiledSlotResources_polynomial {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] :
    ∃ p : Polynomial ℕ, ∀ (P : Prover) (k i : ℕ) (anchor : Fin 9) (budget B : ℕ),
      P.size ≤ B → k ≤ B → budget ≤ B →
      let n := nativeSourceWidth P.n k
      let first := nativeOriginalSourceStep P k i false
      let next := nativeOriginalSourceStep P k i true
      let second := reentryResponseStep next anchor []
      let cap := nativeSourceFormatterCapacity M budget
      let time := M.time.eval budget
      let work := Padded.width M.toTM2ComputableAux cap time
      let pad := 4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time)
      let reserve := numInstr (nativeMarkedExtraction next anchor)+regularTagWidth n+numInstr second.circ+second.outW.length
      let ordinary := 2*n+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length+pad
      let ideal := n+numInstr first.circ+first.outW.length+
        (numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr second.circ+second.outW.length)
      let phase := nativeSourceLoggedPhaseCostForGates M cap time first next anchor 48904
      nativeSourceAttemptTapeWidth first.outW.length next.outW.length work+2 ≤ p.eval B ∧
        ordinary+ideal+phase ≤ p.eval B ∧
        first.inW.length+numInstr first.circ+first.outW.length ≤ p.eval B ∧ reserve ≤ p.eval B := by
  obtain ⟨work,padded,hFormatter⟩ := nativeSourceFormatterResources_polynomial M
  let X : Polynomial ℕ := Polynomial.X
  let extract := 92+Polynomial.C (152^58)*(48*(119*X)+3)+8*(119*X)
  let reserved := 8*extract+2*(118*X)+117+X
  let dispatch := (5^9*2^9)*(75*(2*96066+2)+9+48904)*(2*(2+35*(126*38+92))+75)
  let p := work+2*padded+4*(118*X)+6*X+2*reserved+Polynomial.C (48904+36+dispatch+54)
  refine ⟨p,?_⟩
  intro P k i anchor budget B hP hK hBudget n first next second cap time workArea pad reserve ordinary ideal phase
  have hCore : P.n ≤ P.size := Nat.le_add_right _ _
  have hN : n ≤ 118*B := by
    change nativeSourceWidth P.n k ≤ _
    rw [nativeSourceLiveWidth_eq]
    omega
  have hFirst : first.inW.length+numInstr first.circ+first.outW.length ≤ P.size :=
    nativeSourceOriginalRoundCost_le P k i false
  have hNext : next.inW.length+numInstr next.circ+next.outW.length ≤ P.size :=
    nativeSourceOriginalRoundCost_le P k i true
  have hWork : workArea ≤ work.eval B := (hFormatter budget).1.trans (evalNat_monotone work hBudget)
  have hPad : pad ≤ padded.eval B := (hFormatter budget).2.trans (evalNat_monotone padded hBudget)
  have hSum : n+P.size ≤ 119*B := by omega
  have hExtract :
      92+152^58*(48*(n+P.size)+3)+8*(n+P.size) ≤ extract.eval B := by
    simp only [extract,X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left (152^58) (by omega :
        48*(n+P.size)+3 ≤ 48*(119*B)+3)) 92)
      (Nat.mul_le_mul_left 8 hSum)
  have hReserve : reserve ≤ reserved.eval B := by
    have h := nativeSourceOriginalReservedCost_le P k i anchor
    simp only [reserved,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    change reserve ≤ _ at h
    omega
  have hTape : nativeSourceAttemptTapeWidth first.outW.length next.outW.length workArea+2 ≤ 2*B+work.eval B+54 := by
    rw [nativeSourceAttemptTapeWidth_eq]
    omega
  have hOrdinary : ordinary ≤ 2*(118*B)+2*B+padded.eval B := by unfold ordinary; omega
  have hIdeal : ideal ≤ 118*B+B+reserved.eval B+48904+18 := by unfold ideal reserve at *; omega
  have hPhase : phase ≤ 118*B+B+padded.eval B+reserved.eval B+dispatch+18 := by
    unfold phase nativeSourceLoggedPhaseCostForGates
    change n+numInstr first.circ+first.outW.length+
      (pad+numInstr (nativeMarkedExtraction next anchor)+dispatch)+
        (18+regularTagWidth n+numInstr second.circ+second.outW.length) ≤ _
    unfold reserve at hReserve
    clear_value dispatch
    omega
  clear_value dispatch
  simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

end QSampVerif.HNTest.NativeLabel
