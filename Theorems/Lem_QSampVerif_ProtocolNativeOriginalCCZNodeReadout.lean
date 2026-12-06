import Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut
import Theorems.Lem_QSampVerif_ProtocolCCZViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 10000
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical Matrix

/-- Compose complete adaptive raw reply blocks. At a rejected boundary
the output is zero and the current density keeps its original weight
at all surviving boundaries. -/
noncomputable def nativeGuardedBlockOutput {O : Type*}
    (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool) (width : ℕ)
    (terminal : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ → O → ℂ) :
    ℕ → ℕ → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ → O → ℂ
  | 0, _, history, ρ, z => terminal history ρ z
  | n+1, start, history, ρ, z =>
    ∑ a : Path P start width,
      let tr := adaptiveResourceHistory P next start width a history
      let K := adaptivePathKraus P next start width a history
      if admit tr then nativeGuardedBlockOutput P next admit width terminal n (start+width) tr (K * ρ * Kᴴ) z
      else 0

/-- A guarded chronological block fold computes the actual original
raw accepted output whenever crossing a rejected boundary rules out
every accepted continuation of that same history. -/
theorem nativeAcceptedOutput_guardedBlocks {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (width count remaining : ℕ) (base : Transcript)
    (hReject : ∀ past, base <+: past → admit past = false → ∀ tr, past <+: tr → output tr = none)
    (start stop : ℕ) (hStop : stop = start+count*width) (history : Transcript) (hHistory : base <+: history)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : O) :
    let terminal (tr : Transcript) (σ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      nativeAcceptedOutput P next output stop remaining tr σ
    nativeAcceptedOutput P next output start (count*width+remaining) history ρ z =
      nativeGuardedBlockOutput P next admit width terminal count start history ρ z := by
  intro terminal
  induction count generalizing start history ρ with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at hStop
    simp only [Nat.zero_mul,Nat.zero_add,nativeGuardedBlockOutput,terminal,hStop]
  | succ k ih =>
    have hLength : (k+1)*width+remaining = width+(k*width+remaining) := by
      rw [Nat.succ_mul]
      omega
    have hExt (a : Path P start width) :
        history <+: adaptiveResourceHistory P next start width a history := List.prefix_append _ _
    have hGuard (a : Path P start width) :
        let past := adaptiveResourceHistory P next start width a history
        admit past = false → ∀ tr, past <+: tr → output tr = none :=
      hReject _ (hHistory.trans (hExt a))
    rw [hLength,nativeAcceptedOutput_resourceCut P next output admit start width (k*width+remaining) history hGuard]
    unfold nativeGuardedBlockOutput
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    have hStop' : stop = (start+width)+k*width := by
      calc
        stop = start+(k+1)*width := hStop
        _ = start+(k*width+width) := congrArg (start+·) (Nat.succ_mul _ _)
        _ = _ := by omega
    split
    · exact ih (start+width) hStop' _ (hHistory.trans (hExt a)) _
    · rfl

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- The original Section 10 readout is the fold of its original
node-sized raw paths. The original state guard is tested at each
actual node boundary, and the resulting terminal history starts the
same target suffix. -/
theorem protocolNativeRetainedFourOutput_cczNodeReadout
    (beforeCCZ prior V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript)
    {v d ambient : ℕ} (R : NativeCCZRun v d ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let x := commonInput lam C
    let begin := beforeCCZ.rounds x
    let stop := prior.rounds x
    let remaining := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let state (tr : Transcript) := R.stateAt split tracks begin (V.msgBound x) tr
    let admit (tr : Transcript) := (state (tr.take stop)).isSome
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind
      (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
    let terminal (tr : Transcript) (σ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      nativeAcceptedOutput P next output stop remaining tr σ
    history.length = begin → stop = begin+R.horizon → V.rounds x = stop+remaining →
    (∀ tr, history <+: tr → prior.output (prior.view x tape tr) = (state tr).map (fun _ => [])) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take stop))).isSome = true) →
    ∀ ρ, protocolNativeRetainedFourOutput V lam C P begin tape history ρ =
      nativeGuardedBlockOutput P next admit cczDistillationNodeRounds terminal R.nodes begin history ρ := by
  intro x begin stop remaining next state admit output terminal hHistory hStop hTarget hState hAccept ρ
  have hPriorLen : history.length ≤ stop := by rw [hHistory,hStop]; exact Nat.le_add_right _ _
  have hReject (past : Transcript) (hPast : history <+: past) (hFail : admit past = false)
      (τ : Transcript) (hτ : past <+: τ) : output τ = none := by
    have hPrefix : history <+: τ.take stop := by
      rw [List.prefix_take_iff]
      exact ⟨hPast.trans hτ,hPriorLen⟩
    cases hRaw : V.output (V.view x tape τ) with
    | none => simp only [output,hRaw,Option.bind_none]
    | some z =>
      have hOk : (V.output (V.view x tape τ)).isSome = true := by rw [hRaw]; rfl
      have hAccepted := hAccept τ hOk
      rw [hState (τ.take stop) hPrefix,Option.isSome_map] at hAccepted
      have hTake : (τ.take stop).take (past.take stop).length = past.take stop :=
        (List.prefix_iff_eq_take.mp (hτ.take stop)).symm
      have hCurrent := R.stateAt_prefix_isSome split tracks begin (V.msgBound x) (past.take stop).length
        (τ.take stop) hAccepted
      rw [hTake] at hCurrent
      exact Bool.noConfusion (hCurrent.symm.trans hFail)
  have hRounds : V.rounds x-begin = R.nodes*cczDistillationNodeRounds+remaining := by
    change stop = begin+R.nodes*cczDistillationNodeRounds at hStop
    rw [hTarget,hStop,Nat.add_assoc,Nat.add_sub_cancel_left]
  funext z
  change nativeAcceptedOutput P next output begin (V.rounds x-begin) history ρ z = _
  rw [hRounds]
  exact nativeAcceptedOutput_guardedBlocks P next output admit cczDistillationNodeRounds R.nodes remaining history
    hReject begin stop hStop history (List.prefix_refl _) ρ z

end QSampVerif.HNTest.NativeMeasurement
