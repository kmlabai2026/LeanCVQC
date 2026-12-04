import Theorems.Lem_QSampVerif_NativeSourceScheduledCosts
import Theorems.Lem_QSampVerif_HNNativePrefixResources

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open NativeFixedTranscript Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private def scheduledKeepBudget {T : Type*} [Semiring T] (dilation parity : T) : T :=
  8*(dilation+parity+31) + (5^9*2^9*96066*(2*(2+35*(126*38+92))+75)+158)+2+
    ((123*5^9*2^20*48888)*(2*(2+35*(126*55+92))+75))+18

private theorem scheduledKeepBudget_le {D₁ D₂ T₁ T₂ : ℕ} (hD : D₁ ≤ D₂) (hT : T₁ ≤ T₂) :
    scheduledKeepBudget D₁ T₁ ≤ scheduledKeepBudget D₂ T₂ := by
  unfold scheduledKeepBudget
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add hD hT) _)) _) _) _) _

private def scheduledDilationBudget {T : Type*} [Semiring T] (Psize : T) : T :=
  58+152^58*(6*(16*Psize)+3)+3

/-- Uniform gate bound for loading a reply, controlled extraction and
reentry, and the three bounded classical programs of a scheduled attempt. -/
def scheduledAttemptBudget (size program : ℕ) : ℕ :=
  2*(size*(3+35*(126*(size+1)+92))+size) + program + scheduledKeepBudget (scheduledDilationBudget size) (16*size)

theorem scheduledAttemptBudget_mono {a b p q : ℕ} (hSize : a ≤ b) (hProgram : p ≤ q) :
    scheduledAttemptBudget a p ≤ scheduledAttemptBudget b q := by
  unfold scheduledAttemptBudget
  have hLoad : a*(3+35*(126*(a+1)+92))+a ≤ b*(3+35*(126*(b+1)+92))+b := by gcongr
  have hPar := Nat.mul_le_mul_left 16 hSize
  have hD : scheduledDilationBudget a ≤ scheduledDilationBudget b := by
    unfold scheduledDilationBudget
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hPar) _)) _) _
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hLoad) hProgram) (scheduledKeepBudget_le hD hPar)

theorem scheduledAttemptBudget_polynomial :
    ∃ p : Polynomial ℕ, ∀ R, p.eval R = scheduledAttemptBudget R (94+15*R) := by
  let X := (Polynomial.X : Polynomial ℕ)
  refine ⟨2*(X*(3+35*(126*(X+1)+92))+X) + (94+15*X) +
    scheduledKeepBudget (scheduledDilationBudget X) (16*X),?_⟩
  intro R
  simp only [X,scheduledKeepBudget,scheduledDilationBudget,scheduledAttemptBudget,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]

theorem scheduledFormattedAttempt_numInstr_le {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) (anchor : Fin 9) :
    let A := scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip anchor
    numInstr (A.circuit i) ≤ scheduledAttemptBudget P.size
      (94+4*(cap₀+cap₁+cap₂) + numInstr (Padded.circuit D.toTM2ComputableAux cap₀ t₀) +
        numInstr (Padded.circuit C.toTM2ComputableAux cap₁ t₁) + numInstr (Padded.circuit B.toTM2ComputableAux cap₂ t₂)) := by
  intro A
  let G := 94+4*(cap₀+cap₁+cap₂) + numInstr (Padded.circuit D.toTM2ComputableAux cap₀ t₀) +
    numInstr (Padded.circuit C.toTM2ComputableAux cap₁ t₁) + numInstr (Padded.circuit B.toTM2ComputableAux cap₂ t₂)
  change numInstr (A.circuit i) ≤ scheduledAttemptBudget P.size G
  have hFmt : numInstr A.formatRecord ≤ G := by
    change numInstr (scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip).circuit ≤ _
    unfold scheduledReplyFormat
    dsimp only
    refine (placedFormat_numInstr_le D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
      bits C₀ d κ L modes i code clip _ _).trans ?_
    unfold G
    omega
  have hRecord (j : ℕ) {tape : ℕ} (bank : MessageBank (markedOriginalStep P j).inW.length tape) :
      numInstr (runtimeRecord (markedOriginalStep P j) bank) ≤ P.size*(3+35*(126*(P.size+1)+92))+P.size := by
    let step := markedOriginalStep P j
    have hStep : step.inW.length + numInstr step.circ + step.outW.length ≤ P.size := originalStep_size_le P j
    have hIn : step.inW.length ≤ P.size := by omega
    have hOut : numInstr step.circ + step.outW.length ≤ P.size := by omega
    refine (runtimeRecord_numInstr_le step bank).trans ?_
    have hLoad : step.inW.length*(3+35*(126*(step.inW.length+1)+92)) ≤ P.size*(3+35*(126*(P.size+1)+92)) := by
      gcongr
    exact (by
      change step.inW.length*(3+35*(126*(step.inW.length+1)+92)) + numInstr step.circ + step.outW.length ≤ _
      rw [Nat.add_assoc]
      exact Nat.add_le_add hLoad hOut)
  have hFirst := hRecord (2*i.val) A.firstPorts.bank
  have hSecond := hRecord (2*i.val+1) A.secondPorts.bank
  let step := markedOriginalStep P (2*i.val+1)
  have hStep : step.inW.length + numInstr step.circ + step.outW.length ≤ P.size := originalStep_size_le P (2*i.val+1)
  have hCore : P.n ≤ P.size := Nat.le_add_right ..
  have hPar : parityFactorBudget step ≤ 16*P.size := by
    unfold parityFactorBudget
    omega
  have hDilation : numInstr (flaggedPauliDilation step anchor) ≤ scheduledDilationBudget P.size := by
    refine (flaggedPauliDilation_size step anchor).trans ?_
    unfold scheduledDilationBudget
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hPar) _)) _) _
  have hKeep : numInstr (NativeMarkedKeepLayout.circuit step anchor) ≤
      scheduledKeepBudget (numInstr (flaggedPauliDilation step anchor)) (parityFactorBudget step) :=
    nativeMarkedKeepCompiler_size_le (kept P.n) (continuation P.n) (reentry P.n) step anchor
  have hKeepBound := hKeep.trans (scheduledKeepBudget_le hDilation hPar)
  rw [A.circuit_numInstr]
  let R := P.size*(3+35*(126*(P.size+1)+92))+P.size
  let K := scheduledKeepBudget (scheduledDilationBudget P.size) (16*P.size)
  change numInstr (runtimeRecord A.first A.firstPorts.bank) ≤ R at hFirst
  change numInstr (runtimeRecord A.second A.secondPorts.bank) ≤ R at hSecond
  change numInstr (NativeMarkedKeepLayout.circuit step anchor) ≤ K at hKeepBound
  change numInstr (runtimeRecord A.first A.firstPorts.bank) + numInstr A.formatRecord +
      numInstr (NativeMarkedKeepLayout.circuit step anchor) + numInstr (runtimeRecord A.second A.secondPorts.bank) ≤ 2*R+G+K
  omega

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
