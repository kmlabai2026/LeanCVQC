import Theorems.Lem_QSampVerif_BoundedStackPaddedRound

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing
open E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- For one fixed classical machine the physical work width and gate
count are bounded by polynomials in a common time and capacity bound. -/
theorem boundedCircuit_polynomials {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] :
    ∃ work gates : Polynomial ℕ, ∀ (N cap t : ℕ), cap ≤ N → t ≤ N →
      width M.toTM2ComputableAux cap t ≤ work.eval N ∧ numInstr (circuit M.toTM2ComputableAux cap t) ≤ gates.eval N := by
  let A := M.toTM2ComputableAux
  let fields : Polynomial ℕ := Polynomial.C (Fintype.card M.tm.Λ)+Polynomial.C (Fintype.card M.tm.σ)+
    Polynomial.X * Polynomial.C (∑ k, Fintype.card (M.tm.Γ k))
  let arity := lookupArity M.tm.m
  let scale := 2*arity+2^arity*(2*(2+35*(126*(arity+1)+92))+75)
  let row (ins outs : Polynomial ℕ) (bits : ℕ) := ins+outs+outs*Polynomial.C bits+Polynomial.C bits+5
  let work := row (2*Polynomial.X) fields 2+(Polynomial.X+1)*row fields fields arity+row fields (2*Polynomial.X) 2
  let gates := Polynomial.X*(fields*Polynomial.C (scale+1))+131922*fields+131920*(2*Polynomial.X)
  refine ⟨work,gates,?_⟩
  intro N cap t hCap hTime
  let F := fieldCount M.tm.Γ M.tm.Λ M.tm.σ cap
  let FN := fields.eval N
  have hFields : F ≤ FN := by
    simpa only [F,FN,fields,fieldCount_eq,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X] using
      Nat.add_le_add_left (Nat.mul_le_mul_right (∑ k, Fintype.card (M.tm.Γ k)) hCap)
        (Fintype.card M.tm.Λ+Fintype.card M.tm.σ)
  constructor
  · have hW : width A cap t =
        (2*cap+F+F*2+2+5)+(t+1)*(F+F+F*arity+arity+5)+(F+2*cap+2*cap*2+2+5) := by
      unfold width
      simp only [inputCodecWidth,outputCodecWidth,historyWidth,nativeStepWidth,NativeProgramInterpreter.width]
      simp only [Nat.add_assoc]
      rfl
    rw [show width M.toTM2ComputableAux cap t = width A cap t from rfl,hW]
    simp only [work,row,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
    change _ ≤ (2*N+FN+FN*2+2+5)+(N+1)*(FN+FN+FN*arity+arity+5)+(FN+2*N+2*N*2+2+5)
    gcongr
  · have hStep : numInstr (nativeStep M.tm.m cap) ≤ F*scale := by
      simpa only [F,fieldCount_eq,scale,arity] using nativeStep_numInstr_le M.tm.m cap
    have hHist := Nat.mul_le_mul_left t (Nat.add_le_add_right hStep F)
    have hG := (circuit_numInstr_le A cap t).trans (Nat.add_le_add_right (Nat.add_le_add_right hHist _) _)
    refine hG.trans ?_
    change t*(F*scale+F)+131922*F+131920*(2*cap) ≤ _
    simp only [gates,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    change _ ≤ N*(FN*(scale+1))+131922*FN+131920*(2*N)
    rw [show F*scale+F = F*(scale+1) by ring]
    gcongr

end QSampVerif.BoundedStackExecution.Padded
