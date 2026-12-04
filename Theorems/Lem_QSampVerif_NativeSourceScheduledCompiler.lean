import Theorems.Lem_QSampVerif_NativeSourceScheduledCertificates
import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterMachine
import Theorems.Lem_QSampVerif_NativeSourceScheduledTerminalPayoff
import Theorems.Lem_QSampVerif_NativeSourceScheduledResource
import Theorems.Lem_QSampVerif_NativeSourceScheduledWordsBudget
import Theorems.Lem_QSampVerif_NativeSourceMomentParameters
import Theorems.Lem_QSampVerif_FiniteStackAlphabet

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original scheduled source compiles with one resource polynomial,
including each conditional-event circuit and the full terminal payoff. -/
theorem scheduledSourceCompiler {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) (right : Bool) :
    ∃ budget : Polynomial ℕ, ∀ (V : ClassicalVerifier) (P : Prover) (input code : Str) (C₀ d κ L bits : ℕ)
      (modes : List RSPComputationMode),
    let K := modes.length
    let N := rspAttemptCount C₀ K d
    let original := N*rspAttemptCoinWidth S κ L bits
    let clip := V.msgBound input
    let R := original + N + K + P.size + input.length + code.length + clip + C₀ + d + κ + L + bits
    let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
    let r := (d : ℝ)/(2*K)
    ∀ (anchor : Fin N → Fin 9),
    1 ≤ C₀ → 0 < d → d ≤ K → q ∈ Set.Ioo 0 1 →
    (∀ coin : RSPAttemptCoins S κ L bits,
      let trial := sourceTrial (sampleSourceCoins (bits+120) coin.test)
      let msg := rspAttemptFirstPacket (.test trial) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
    (∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
    ∃ m : ℕ, ∃ X : NativeMarkedCounterTrajectory m K d,
      bornWeight (X.state 0) = 1 ∧
      (∀ y, (X.counts 0 y).failures.val = 0) ∧
      (∀ i < N, ∀ y, (X.prior i y).Lawful (X.attempt i y) (X.counts (i+1) y)) ∧
      (∀ i < N, ∀ c, X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c*q) ∧
      (∀ i < N, ∀ c, X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c*(1-q)) ∧
      (∀ i < N, ∀ c, 0 < X.mass i c →
        ∃ cert : SourceCounterEventMixtureCircuit S κ L bits r (X.mass i c) (X.winRate q i c) (X.failureRate q i c),
          sourcePrefixBudget cert.base.first cert.base.second cert.base.program ≤ budget.eval R) ∧
      (∀ pay : SourceCounters N K d → ℝ,
        (∑ y : Qubits m, pay (X.counts N y)*‖X.state N y‖^2) =
          sourceHistoryAverage (original := original) d
            (nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay)) := by
  obtain ⟨f,M,alphabet,hMsg⟩ := scheduledCircuit_messages hS reference
  obtain ⟨f₀,f₁,f₂,D₀,C₀m,B₀,hSpec⟩ := scheduledFormat_wordMachines hS reference right
  obtain ⟨fCount,U₀,hRead⟩ := scheduledFormatted_counterMachine hS
  letI := alphabet
  let D := FiniteStackAlphabet.normalize D₀
  let _ : ∀ j, Fintype (D.tm.Γ j) := FiniteStackAlphabet.normalizeAlphabet D₀
  let C := FiniteStackAlphabet.normalize C₀m
  let _ : ∀ j, Fintype (C.tm.Γ j) := FiniteStackAlphabet.normalizeAlphabet C₀m
  let B := FiniteStackAlphabet.normalize B₀
  let _ : ∀ j, Fintype (B.tm.Γ j) := FiniteStackAlphabet.normalizeAlphabet B₀
  let U := FiniteStackAlphabet.normalize U₀
  let _ : ∀ j, Fintype (U.tm.Γ j) := FiniteStackAlphabet.normalizeAlphabet U₀
  obtain ⟨pM,hM⟩ := scheduledMachineClock_resources M
  obtain ⟨pD,hD⟩ := scheduledMachineClock_resources D
  obtain ⟨pC,hCClock⟩ := scheduledMachineClock_resources C
  obtain ⟨pB,hB⟩ := scheduledMachineClock_resources B
  obtain ⟨pU,hU⟩ := scheduledMachineClock_resources U

  obtain ⟨pCert,hCertBudget⟩ := scheduledCertificateBudget_polynomial
  let Z := (Polynomial.X : Polynomial ℕ)
  let word := 40000*(Z+1)+100*Z*(2*Z+1)
  let minCap := 16*Z+60
  let clockInput := word+minCap
  let workspace := Z+(pM+pD+pC+pB+pU).comp clockInput
  refine ⟨pCert.comp workspace,?_⟩
  intro V P input code C₀ d κ L bits modes K N original clip R q r anchor hC hd hdK hq hTest hSecond hPrep
  let ell := word.eval R
  let minimum := minCap.eval R
  have hEll : ell = 40000*(R+1)+100*R*(2*R+1) := by
    simp only [ell,word,Z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
  have hMin : minimum = 16*R+60 := by
    simp only [minimum,minCap,Z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  have hLin : 40000*(R+1) ≤ ell := by rw [hEll]; omega
  have hP : P.size ≤ R := by unfold R; omega
  have hN : N ≤ R := by unfold R; omega
  have hK : K ≤ R := by unfold R; omega
  have hClipBound : clip ≤ R := by unfold R; omega
  have hInput : original+C₀+d+κ+L+bits+N+K+input.length+code.length+clip ≤ R := by unfold R; omega
  have hCode : code.length+clip ≤ R := by omega
  let time := M.time.eval ell
  let cap := minimum+ell+time*pushMax M.tm.m
  obtain ⟨hMinM,hFitM,hWorkM⟩ := hM ell minimum
  let t₀ := D.time.eval ell
  let cap₀ := minimum+ell+t₀*pushMax D.tm.m
  obtain ⟨hMinD,hFitD,hWorkD⟩ := hD ell minimum
  let t₁ := C.time.eval ell
  let cap₁ := minimum+ell+t₁*pushMax C.tm.m
  obtain ⟨hMinC,hFitC,hWorkC⟩ := hCClock ell minimum
  let t₂ := B.time.eval ell
  let cap₂ := minimum+ell+t₂*pushMax B.tm.m
  obtain ⟨hMinB,hFitB,hWorkB⟩ := hB ell minimum
  let tCount := U.time.eval ell
  let capCount := minimum+ell+tCount*pushMax U.tm.m
  obtain ⟨hMinU,hFitU,hWorkU⟩ := hU ell minimum

  have hWidth : P.size ≤ 2*cap := by
    have hm : minimum ≤ cap := hMinM
    omega
  have hFit₀ : 36 ≤ cap₀ := by
    have hm : minimum ≤ cap₀ := hMinD
    omega
  have hFit₁ : 54 ≤ cap₁ := by
    have hm : minimum ≤ cap₁ := hMinC
    omega
  have hFit₂ : 3 ≤ cap₂ := by
    have hm : minimum ≤ cap₂ := hMinB
    omega
  let w := Padded.width M.toTM2ComputableAux cap time
  let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
  let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
  let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
  let wCount := Padded.width U.toTM2ComputableAux capCount tCount
  let g := numInstr (Padded.circuit M.toTM2ComputableAux cap time)
  let g₀ := numInstr (Padded.circuit D.toTM2ComputableAux cap₀ t₀)
  let g₁ := numInstr (Padded.circuit C.toTM2ComputableAux cap₁ t₁)
  let g₂ := numInstr (Padded.circuit B.toTM2ComputableAux cap₂ t₂)
  let gCount := numInstr (Padded.circuit U.toTM2ComputableAux capCount tCount)
  let base := baseWidth original N K bits w₀ w₁ w₂
  let reserved := (2*N)*(w+P.size+4)
  let extra := base+reserved
  let A (i : Fin N) := scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
  let prepass := scheduledCircuit (time := time) P original N bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
  let seed := ((originalCoins original N K bits).trans (initialInBase original N K bits w₀ w₁ w₂)).trans (coreWire base reserved)
  let marksInArena := fun j => coreWire base reserved (initialInBase original N K bits w₀ w₁ w₂ (marks original N K bits j))
  let zeroInArena := coreWire base reserved (initialInBase original N K bits w₀ w₁ w₂ (zeroWire original N K bits))
  let words := scheduledWords original N bits w₀ w₁ w₂ C₀ d κ L modes
  let word₀ := fun i : Fin N => diagnosisWord (original := original) (rawWidth := (A i).first.outW.length) bits C₀ d κ L modes i code clip
  let word₁ := fun i : Fin N => continuationWord (original := original) bits C₀ d κ L modes i
  let word₂ := fun i : Fin N => policyWord (original := original) bits C₀ d κ L modes i
  let counter := fun i => markedPrefixCounterWord A i C₀ d κ L bits clip modes seed marksInArena zeroInArena code input
  have hWords (j : Fin (2*N)) : (words j).length ≤ ell := by
    apply (scheduledWords_length_le original N bits w₀ w₁ w₂ C₀ d κ L modes j).trans
    omega
  have hWords₀ (i : Fin N) : (word₀ i).length ≤ ell := by
    apply (diagnosisWord_length_le bits C₀ d κ L modes i code clip).trans
    omega
  have hWords₁ (i : Fin N) : (word₁ i).length ≤ ell := by
    apply (continuationWord_length_le bits C₀ d κ L modes i).trans
    omega
  have hWords₂ (i : Fin N) : (word₂ i).length ≤ ell := by
    apply (policyWord_length_le bits C₀ d κ L modes i).trans
    omega
  have hCounterWord (i : ℕ) (hi : i < N) : (counter i).length ≤ ell := by
    apply (markedPrefixCounterWord_length_le A i C₀ d κ L bits clip hi.le modes seed marksInArena zeroInArena code input).trans
    have hMul : i*(2*clip+1) ≤ R*(2*R+1) := Nat.mul_le_mul (hi.le.trans hN) (by omega)
    rw [hEll]
    rw [show 100*R*(2*R+1) = 100*(R*(2*R+1)) by ring]
    have hSum : original+C₀+d+κ+L+bits+i+K+code.length+input.length+8 ≤ R+8 := by omega
    change 100*(original+C₀+d+κ+L+bits+i+K+code.length+input.length+8+i*(2*clip+1)) ≤ _
    omega
  have hCountBound (i : ℕ) (hi : i < N) : 12*i+2*(K+d)+12 ≤ capCount := by
    change minimum ≤ capCount at hMinU
    omega
  have hTime (j : Fin (2*N)) : M.time.eval (words j).length ≤ time := (hFitM _ (hWords j)).1
  have hCap (j : Fin (2*N)) : (words j).length+time*pushMax M.tm.m ≤ cap := (hFitM _ (hWords j)).2
  have hTime₀ (i : Fin N) : D.time.eval (word₀ i).length ≤ t₀ := (hFitD _ (hWords₀ i)).1
  have hTime₁ (i : Fin N) : C.time.eval (word₁ i).length ≤ t₁ := (hFitC _ (hWords₁ i)).1
  have hTime₂ (i : Fin N) : B.time.eval (word₂ i).length ≤ t₂ := (hFitB _ (hWords₂ i)).1
  have hCap₀ (i : Fin N) : (word₀ i).length+t₀*pushMax D.tm.m ≤ cap₀ := (hFitD _ (hWords₀ i)).2
  have hCap₁ (i : Fin N) : (word₁ i).length+t₁*pushMax C.tm.m ≤ cap₁ := (hFitC _ (hWords₁ i)).2
  have hCap₂ (i : Fin N) : (word₂ i).length+t₂*pushMax B.tm.m ≤ cap₂ := (hFitB _ (hWords₂ i)).2
  have hWordsSpec (i : Fin N) : FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length)
      S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip :=
    hSpec original N (A i).first.outW.length bits C₀ d κ L modes i code clip hC hd hdK
  have hMessage := hMsg P original N bits w₀ w₁ w₂ C₀ d κ L cap time modes hWidth hC hd hdK hTime hCap
  have hFormat (i : Fin N) : D.time.eval (word₀ i).length ≤ t₀ ∧ C.time.eval (word₁ i).length ≤ t₁ ∧
      B.time.eval (word₂ i).length ≤ t₂ ∧
      (word₀ i).length+t₀*pushMax D.tm.m ≤ cap₀ ∧ (word₁ i).length+t₁*pushMax C.tm.m ≤ cap₁ ∧
      (word₂ i).length+t₂*pushMax B.tm.m ≤ cap₂ ∧
      FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length) S reference right f₀ f₁ f₂
        bits C₀ d κ L modes i code clip := ⟨hTime₀ i,hTime₁ i,hTime₂ i,hCap₀ i,hCap₁ i,hCap₂ i,hWordsSpec i⟩
  have hOutput := hRead (original := original) (time := time) reference right P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor input V rfl hC hd hdK hTime hCap hFormat
  let X := scheduledFormattedTrajectory (S := S) (time := time) P original N M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor
  obtain ⟨hInit,hInitFailures,hLaw,hKeep,hTestMass,hCertificates⟩ :=
    scheduledFormatted_certificates (S := S) (time := time) reference right P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ U capCount tCount input V
      bits C₀ d κ L modes code clip rfl anchor hC hd hdK hTime hCap hTime₀ hTime₁ hTime₂
      hCap₀ hCap₁ hCap₂ hWordsSpec hMessage hTest hSecond hPrep hq
      (fun i hi => (hFitU _ (hCounterWord i hi)).1) (fun i hi => (hFitU _ (hCounterWord i hi)).2)
      hCountBound (fun i hi => hOutput i hi.le)
  refine ⟨arenaWidth P.n N extra,X,hInit,hInitFailures,hLaw,hKeep,hTestMass,?_,?_⟩
  · intro i hi c hc
    obtain ⟨cert,hCert⟩ := hCertificates i hi c hc
    let T := workspace.eval R
    have hT : T = R+(pM.eval (ell+minimum)+pD.eval (ell+minimum)+pC.eval (ell+minimum)+pB.eval (ell+minimum)+pU.eval (ell+minimum)) := by
      simp only [T,workspace,clockInput,Z,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_X,ell,minimum]
    change cap + time + w + g ≤ pM.eval (ell+minimum) at hWorkM
    change cap₀ + t₀ + w₀ + g₀ ≤ pD.eval (ell+minimum) at hWorkD
    change cap₁ + t₁ + w₁ + g₁ ≤ pC.eval (ell+minimum) at hWorkC
    change cap₂ + t₂ + w₂ + g₂ ≤ pB.eval (ell+minimum) at hWorkB
    change capCount + tCount + wCount + gCount ≤ pU.eval (ell+minimum) at hWorkU
    have hSize : P.n ≤ P.size := Nat.le_add_right ..
    let G := 94+4*(cap₀+cap₁+cap₂)+g₀+g₁+g₂
    have hAll : ∀ z ∈ [P.n,P.size,original,N,K,bits,w₀,w₁,w₂,w,cap,g,wCount,capCount,gCount], z ≤ T := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega⟩
    have hFmt : G ≤ 94+15*T := by unfold G; omega
    have hPrefix := scheduledFormattedPrefix_budget_le (original := original) (time := time) P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor ⟨i,hi⟩
    refine ⟨cert,(hCert.trans (Nat.add_le_add_right (Nat.add_le_add_right hPrefix _) _)).trans ?_⟩
    rw [Polynomial.eval_comp]
    exact hCertBudget T P.n P.size original N K bits w₀ w₁ w₂ w cap g G wCount capCount gCount hAll hFmt
  · exact scheduledFormatted_terminalPayoff (S := S) (time := time) reference right P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor hdK hTime hCap hTime₀
      hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWordsSpec hMessage

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
