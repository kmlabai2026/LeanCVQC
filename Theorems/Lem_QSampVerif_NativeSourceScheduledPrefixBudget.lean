import Theorems.Lem_QSampVerif_NativeSourceScheduledAttemptCosts

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open MarkedRuntimeAttempt SourceMarkNativeTicket Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The prefix budget includes the complete physical arena, the compiled
message prepass, and every earlier original attempt. -/
theorem scheduledFormattedPrefix_budget_le {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (i : Fin rounds) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let w := Padded.width M.toTM2ComputableAux cap time
    let g := numInstr (Padded.circuit M.toTM2ComputableAux cap time)
    let G := 94+4*(cap₀+cap₁+cap₂) + numInstr (Padded.circuit D.toTM2ComputableAux cap₀ t₀) +
      numInstr (Padded.circuit C.toTM2ComputableAux cap₁ t₁) + numInstr (Padded.circuit B.toTM2ComputableAux cap₂ t₂)
    let A := fun j => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(w+P.size+4)
    sourcePrefixBudget (A i).first (A i).second (prefixCircuit A prepass i.val) ≤
      arenaWidth P.n rounds (base+reserved) + 3*P.size + 3 +
        (protectedWidth original rounds bits+K*(bits+bits)+K*(122*(1050*(8*(bits+1)+3)))) +
        (2*rounds)*(4*cap+g)+rounds*scheduledAttemptBudget P.size G := by
  intro K w₀ w₁ w₂ w g G A prepass base reserved
  have hPre := scheduledCircuit_numInstr_le (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
  have hTickets := ticketCircuit_numInstr_le original rounds K bits d
  have hPreBound : numInstr prepass ≤ protectedWidth original rounds bits+K*(bits+bits)+K*(122*(1050*(8*(bits+1)+3)))+
      (2*rounds)*(4*cap+g) := hPre.trans (Nat.add_le_add_right hTickets _)
  have hAttempts (j : Fin rounds) : numInstr ((A j).circuit j) ≤ scheduledAttemptBudget P.size G :=
    scheduledFormattedAttempt_numInstr_le (original := original) (time := time) P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
  have hPrefix := prefixCircuit_numInstr_le A prepass i.val (scheduledAttemptBudget P.size G) hAttempts
  have hMul := Nat.mul_le_mul_right (scheduledAttemptBudget P.size G) (Nat.min_le_right i.val rounds)
  have hSize₀ : (A i).first.inW.length + numInstr (A i).first.circ + (A i).first.outW.length ≤ P.size :=
    originalStep_size_le P (2*i.val)
  have hSize₁ : (A i).second.inW.length + numInstr (A i).second.circ + (A i).second.outW.length ≤ P.size :=
    originalStep_size_le P (2*i.val+1)
  have hCore : P.n ≤ P.size := Nat.le_add_right ..
  change arenaWidth P.n rounds (base+reserved) + P.n + (A i).first.inW.length + (A i).first.outW.length +
    (A i).second.outW.length + numInstr (A i).first.circ + numInstr (A i).second.circ +
    numInstr (prefixCircuit A prepass i.val) + 3 ≤ _
  omega

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
