import Theorems.Lem_QSampVerif_NativeSourceScheduledFormatLayout
import Theorems.Lem_QSampVerif_NativeSourceScheduledPrepass
import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticPolicy
import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterComposition
import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticDiagnosis
import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticContinuation

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout HonestSourceEval
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def diagnosisWord {original rounds rawWidth : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (i : Fin rounds) (code : Str) (clip : ℕ) : Template (width original rounds modes.length bits + rawWidth) :=
  let K := modes.length
  let e := coreWire (width original rounds K bits) rawWidth
  let raw : Template (width original rounds K bits + rawWidth) :=
    List.ofFn (fun j => Sum.inr (packetWire (width original rounds K bits) rawWidth j))
  independentMarkedStaticDiagnosisFields ((originalCoins original rounds K bits).trans e) C₀ d κ L bits i.val modes
    ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    ((diagnosisCoins original rounds K bits i).trans e) code (raw.take clip)

def continuationWord {original rounds : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) :
    Template (width original rounds modes.length bits) :=
  independentMarkedStaticContinuationFields C₀ d κ L bits i.val modes (tapeLayout original rounds modes.length bits)
    (twirlCoins original rounds modes.length bits i) (phaseCoin original rounds modes.length bits i)

def policyWord {original rounds : ℕ} (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) :
    Template (width original rounds modes.length bits) :=
  rspMarkedStaticTemplate C₀ d κ L bits (2*i.val) modes (tapeLayout original rounds modes.length bits)

/-- The compiled diagnosis reads the original clipped ordered ciphertext
reply, and the same diagnosis coins as the original message prepass. -/
theorem diagnosisWord_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
    ∀ (original rounds rawWidth bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds)
      (code : Str) (clip : ℕ) (x : Qubits (width original rounds modes.length bits + rawWidth))
      (tape : RSPMarkedTape modes.length),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    let K := modes.length
    let coins := x ∘ coreWire (width original rounds K bits) rawWidth
    let reply := (List.ofFn (x ∘ packetWire (width original rounds K bits) rawWidth)).take clip
    (∀ j, coins (marks original rounds K bits j) = tape.marks j) →
    (∀ j k, coins (families original rounds K bits (j,k)) = decide (sourceDefectFamilyIndex (tape.families j) = k)) →
    f (instantiate x (diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip)) =
      markedDefectPayload (independentMarkedStaticDiagnosisSetting S κ L bits C₀ d i.val modes
        (List.ofFn (coins ∘ originalCoins original rounds K bits)) tape
        (coins ∘ diagnosisCoins original rounds K bits i) reference code reply) := by
  obtain ⟨f,D,hD⟩ := independentMarkedStaticDiagnosis_settingMachine hS reference
  refine ⟨f,D,?_⟩
  intro original rounds rawWidth bits C₀ d κ L modes i code clip x tape hC hd hK K coins reply hMark hFamily
  let e := coreWire (width original rounds K bits) rawWidth
  let raw : Template (width original rounds K bits+rawWidth) :=
    List.ofFn fun j => Sum.inr (packetWire (width original rounds K bits) rawWidth j)
  have hRaw : instantiate x (raw.take clip) = reply := by
    simp only [instantiate,raw,List.map_take,List.map_ofFn]
    rfl
  have hValue := hD ((originalCoins original rounds K bits).trans e) C₀ d κ L bits i.val modes
    ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    ((diagnosisCoins original rounds K bits i).trans e) code (raw.take clip) x tape hC hd hK hMark hFamily
  rw [hRaw] at hValue
  exact hValue

private noncomputable def outputPort {n size cap time : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (work : Fin (Padded.width M.toTM2ComputableAux cap time) ↪ Fin n) (hFit : size ≤ cap) : Fin size ↪ Fin n :=
  (Fin.castLEEmb hFit).trans ((payloadWire cap).trans ((Padded.outputWire M.toTM2ComputableAux cap time).trans work))

/-- The format stage of a concrete original attempt uses three distinct
bounded-stack programs for the diagnosis, continuation, and stopped policy. -/
noncomputable def placedFormat {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)) reserved)) :
    PlacedMarkedFormat i (formatPlace n original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂) reserved i) :=
  let K := modes.length
  let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
  let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
  let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
  let base := baseWidth original rounds K bits w₀ w₁ w₂
  let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let L₀ := diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
    (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw
  let L₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let L₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let ports : MarkedFormatterPorts (base+reserved) := {
    defect := outputPort D (a.trans work) hFit₀
    continuation := outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  (PlacedMarkedFormat.abort i bank).append
    ((PlacedMarkedFormat.diagnosis ports i D C cap₀ t₀ cap₁ t₁ L₀ L₁
        (diagnosisWord (original := original) bits C₀ d κ L modes i code clip)
        (continuationWord (original := original) bits C₀ d κ L modes i) bank
        (fun j => ⟨a j,rfl⟩) (fun j => ⟨b j,rfl⟩)).append
      (PlacedMarkedFormat.controls i (outputPort P (c.trans work) hFit₂) P L₂
        (policyWord (original := original) bits C₀ d κ L modes i) bank (fun j => ⟨c j,rfl⟩)))

/-- The scheduled formatter preserves every initialized extraction
coordinate between the original first reply and the signed instrument. -/
theorem placedFormat_chartTarget_free {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
        (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂)) reserved))
    (j : Fin (regularTagWidth n)) :
    let extra := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width P.toTM2ComputableAux cap₂ t₂) + reserved
    let circuit := (placedFormat (original := original) D C P cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
    ∀ l ∈ circuit, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((defect n).data j)) := by
  intro extra formatter l hl g hg he
  simp only [formatter,placedFormat,PlacedMarkedFormat.append,PlacedMarkedFormat.abort,PlacedMarkedFormat.diagnosis,
    PlacedMarkedFormat.controls,List.mem_append] at hl
  have hTail (a : Fin extra) : attemptPlacement n rounds extra i ((defect n).data j) ≠ arenaTail n rounds extra a :=
    fun h => arenaTail_off_attempt n rounds extra i a ⟨(defect n).data j,h⟩
  rcases hl with hAbort | hPrograms | hPolicy
  · exact priorAbortLoad_chartTarget_free i j l hAbort g hg he
  · apply MarkedFormatterPorts.programCircuit_chartTarget_free _ i D C _ _ _ _ _ _ _ _ j _ _ l hPrograms g hg he
    · rintro ⟨k,hk⟩
      exact hTail _ hk.symm
    · rintro ⟨k,hk⟩
      exact hTail _ hk.symm
  · apply markedPolicyProgramCircuit_chartTarget_free i _ P _ _ j _ l hPolicy g hg he
    rintro ⟨k,hk⟩
    exact hTail _ hk.symm

/-- The current diagnosis reads the original first reply, on the
unmodified report embedding allocated by the scheduled source prepass. -/
noncomputable def scheduledFormattedAttempt {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) (anchor : Fin 9) :
    let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    MarkedRuntimeAttempt P.n rounds (base+reserved) :=
  let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
    (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let ports := MarkedReplyPorts.scheduledPorts (time := time) P base M hWidth i false
  let raw := ports.report.trans (arenaTail P.n rounds (base+reserved))
  let format := placedFormat (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw
    (MarkedReplyPorts.scheduledReport_off_formatterBase (time := time) P base M hWidth i false)
  MarkedReplyPorts.scheduledMarkedAttempt (time := time) P base M hWidth i format.circuit anchor

/-- Run the actual marked source arena, with the independent native
prepass and every original pair of replies in its prescribed order. -/
noncomputable def scheduledFormattedTrajectory {S : QFHEScheme} {cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (original rounds : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9) :
    let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    NativeMarkedCounterTrajectory (arenaWidth P.n rounds (base+reserved)) modes.length d :=
  let K := modes.length
  let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
  let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
  let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
  let base := baseWidth original rounds K bits w₀ w₁ w₂
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁
    cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
  let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
  let position := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
  let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans
    (coreWire base reserved)
  nativeMarkedRunTrajectory (S := S) A prepass (sourceFirstDecoder code) C₀ d κ L bits clip modes seed
    (fun x => (tapeLayout original rounds K bits).read (x ∘ position))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
