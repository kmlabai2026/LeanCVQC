import Theorems.Lem_QSampVerif_NativeSourceScheduledFormatLayout
import Theorems.Lem_QSampVerif_NativeSourceScheduledPrepass
import Theorems.Lem_QSampVerif_RSPNativeMarkedStaticPolicy
import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterComposition
import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticDiagnosis
import Theorems.Lem_QSampVerif_RSPIndependentMarkedStaticContinuation
import Theorems.Lem_QSampVerif_NativeFormatterSpectators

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

/-- The whole formatter only mixes its designated machine work and its
explicit local record destinations. All counter outputs remain blank. -/
theorem placedFormat_targets {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    ∀ (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds extra))
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved)),
    let circuit := (placedFormat (original := original) D C P cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
    ∀ l ∈ circuit, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      u ∈ Set.range bank ∨ ∃ w ∈ formatRecordWires n, attemptPlacement n rounds extra i w = u := by
  intro K w₀ w₁ w₂ base extra bank raw hRaw formatter l hl g hg u hu
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let S : MarkedFormatterPorts extra := {
    defect := outputPort D (a.trans work) hFit₀
    continuation := outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  simp only [formatter,placedFormat,PlacedMarkedFormat.append,PlacedMarkedFormat.abort,PlacedMarkedFormat.diagnosis,
    PlacedMarkedFormat.controls,List.mem_append] at hl
  rcases hl with hAbort | hPrograms | hPolicy
  · exact Or.inr ⟨outcome n .priorAbort,Or.inr (Or.inr (Or.inr rfl)),priorAbortLoad_target_eq i hAbort hg hu⟩
  · rcases S.programCircuit_target_record i D C cap₀ t₀ cap₁ t₁ _ _ _ _ hPrograms hg hu with
      ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨diagnosisWork w₀ w₁ w₂ j,hj⟩
    · exact Or.inl ⟨continuationWork w₀ w₁ w₂ j,hj⟩
    · obtain ⟨a,ha⟩ | ⟨a,ha⟩ := S.output_cases i j
      · exact Or.inr ⟨(defect n).record (.inr a),Or.inl (Or.inl ⟨.inr a,rfl⟩),ha.symm.trans hj⟩
      · exact Or.inr ⟨(continuation n).record a,Or.inl (Or.inr ⟨a,rfl⟩),ha.symm.trans hj⟩
  · rcases markedPolicyProgramCircuit_target_record i _ P _ _ hPolicy hg hu with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Or.inl ⟨policyWork w₀ w₁ w₂ j,hj⟩
    · obtain ⟨w,hw,he⟩ := markedPolicyTarget_cases (n := n) (extra := extra) i j
      apply Or.inr
      refine ⟨outcome n w,?_,he.symm.trans hj⟩
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨.inl 0,(outcome_active n).symm⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)

/-- On each occupied input branch the formatter installs all three
machine records and the previous abort bit on that branch's own wires. -/
theorem placedFormat_occupied {n original rounds rawWidth reserved : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    let place := initialPlace n original rounds K bits w₀ w₁ w₂ reserved
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    ∀ (raw : Fin rawWidth ↪ Fin area)
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved))
      (_hRawChart : ∀ j, raw j ∉ Set.range e)
      (measured : Qubits (width original rounds K bits) → Qubits rawWidth → DefectSetting)
      (selected : Qubits (width original rounds K bits) → MarkedContinuationSetting)
      (policy : Qubits (width original rounds K bits) → SourceSubstitution SourceDefectFamily) (right : Bool)
      (ψ : QState area),
    let source₀ := (diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
      (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw).source
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    (∀ x, ψ x ≠ 0 → (∀ j, x (bank j) = false) ∧
      ∀ w, w ∉ Set.range (proverCore n) → x (e w) = false) →
    (∀ x, ψ x ≠ 0 → f₀ (instantiate (x ∘ source₀) word₀) = markedDefectPayload (measured (x ∘ place) (x ∘ raw))) →
    (∀ x, ψ x ≠ 0 → f₁ (instantiate (x ∘ place) word₁) = List.ofFn (selected (x ∘ place)).record) →
    (∀ x, ψ x ≠ 0 → f₂ (instantiate (x ∘ place) word₂) = List.ofFn (markedPolicyRecord right (policy (x ∘ place)))) →
    ∀ y, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
      bits C₀ d κ L modes i code clip raw hRaw).circuit) ψ y ≠ 0 →
    ∃ x, ψ x ≠ 0 ∧ y ∘ place = x ∘ place ∧ y ∘ raw = x ∘ raw ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (e ((defect n).record (.inr q))) =
        defectRecordBit (measured (x ∘ place) (x ∘ raw)) (.inr q)) ∧
      y ∘ e ∘ (continuation n).record = (selected (x ∘ place)).record ∧
      y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right (policy (x ∘ place)) ∧
      y (priorAbortPort n rounds extra i) = priorAbortRead i x ∧
      ∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j := by
  intro K w₀ w₁ w₂ base extra area e bank place word₀ word₁ word₂ raw hRaw hRawChart measured selected policy right ψ
    source₀ hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hReady hValue₀ hValue₁ hValue₂ y hy
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let T₀ := diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
    (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw
  let T₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let T₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let S : MarkedFormatterPorts extra := {
    defect := outputPort D (a.trans work) hFit₀
    continuation := outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  let port := outputPort P (c.trans work) hFit₂
  let δ := S.programCircuit i D C cap₀ t₀ cap₁ t₁ T₀ T₁ word₀ word₁
  let σ := markedPolicyProgramCircuit i port P T₂ word₂
  let old := priorAbortPort n rounds extra i
  let ψ₁ := runLayered (priorAbortLoad n rounds extra i) ψ
  let ψ₂ := runLayered δ ψ₁
  have hRun : runLayered σ ψ₂ y ≠ 0 := by
    change runLayered (priorAbortLoad n rounds extra i ++ (δ ++ σ)) ψ y ≠ 0 at hy
    simpa only [show ∀ u v : Layered area, ∀ φ, runLayered (u++v) φ = runLayered v (runLayered u φ) from
      fun _ _ _ => List.foldl_append ..] using hy
  have hBankTail (u : _) (j : _) : bank j ≠ e u :=
    fun h => arenaTail_off_attempt n rounds extra i (work j) ⟨u,h.symm⟩
  have hPlaceBank (j : _) : place j ∉ Set.range bank :=
    initialPlace_off_formatPlace n original rounds K bits w₀ w₁ w₂ reserved i j
  have hPlaceChart (j : _) : place j ∉ Set.range e :=
    arenaTail_off_attempt n rounds extra i (coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ j))
  have hRawBank (j : _) : raw j ∉ Set.range bank := by
    rintro ⟨k,hk⟩
    exact hRaw j ⟨formatInBase original rounds K bits w₀ w₁ w₂ i k,hk⟩
  have hDWork (j : _) : T₀.work j = bank (a j) := rfl
  have hCWork (j : _) : T₁.work j = bank (b j) := rfl
  have hPWork (j : _) : T₂.work j = bank (c j) := rfl
  have hControl (j : Fin 3) : ∃ w : NativeMarkedOutcome.Wire,
      (w = .active ∨ w = .missing ∨ w = .expectedBad) ∧ markedPolicyTarget n rounds extra i j = e (outcome n w) :=
    markedPolicyTarget_cases i j
  have hPolicyOff (u : _) (hu : ∀ j, u ≠ markedPolicyTarget n rounds extra i j) :
      u ∉ Set.range (markedPolicyTarget n rounds extra i) := fun ⟨j,hj⟩ => hu j hj.symm
  have hPolicyOffOld : old ∉ Set.range (markedPolicyTarget n rounds extra i) := by
    apply hPolicyOff
    intro j hj
    obtain ⟨w,hw,he⟩ := hControl j
    have h := (outcome n).injective (e.injective (hj.trans he))
    rcases hw with rfl | rfl | rfl <;> cases h
  have hGatherOffOld : old ∉ Set.range (S.layout i).output := fun ⟨j,hj⟩ => S.output_off_outcome i j .priorAbort hj
  have hZeroOutcome (x : Qubits area) (hx : ψ x ≠ 0) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
      x (e (outcome n w)) = false := by
    apply (hReady x hx).2
    rintro ⟨j,hj⟩
    exact (kept n).outcomeOff w hw ⟨regularTagInputWire n j,hj⟩
  have hAbortBlank (x : Qubits area) (hx : x old = true) : ψ x = 0 := by
    by_contra hn
    exact Bool.false_ne_true ((hZeroOutcome x hn .priorAbort (by decide)).symm.trans hx)
  have hAbort (x : Qubits area) (hx : ψ₁ x ≠ 0) := priorAbortLoad_predecessor i ψ hAbortBlank x hx
  have hAbortSeed (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ place = x ∘ place :=
    funext fun j => hSame _ (fun h => hPlaceChart j ⟨outcome n .priorAbort,h.symm⟩)
  have hAbortRaw (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ raw = x ∘ raw :=
    funext fun j => hSame _ (fun h => hRawChart j ⟨outcome n .priorAbort,h.symm⟩)
  have hAbortSrc (x z : Qubits area) (hSame : ∀ j, j ≠ old → z j = x j) : z ∘ source₀ = x ∘ source₀ := by
    funext j
    rcases hj : (finSumFinEquiv.symm j : Fin (width original rounds K bits) ⊕ Fin rawWidth) with k | k
    · change z (Sum.elim place raw (finSumFinEquiv.symm j)) = x (Sum.elim place raw (finSumFinEquiv.symm j))
      rw [hj]
      exact congrFun (hAbortSeed x z hSame) k
    · change z (Sum.elim place raw (finSumFinEquiv.symm j)) = x (Sum.elim place raw (finSumFinEquiv.symm j))
      rw [hj]
      exact congrFun (hAbortRaw x z hSame) k
  have hBlankPayload (z : Qubits area) (hz : ψ₁ z ≠ 0) (j : Fin 90) : z ((S.layout i).output j) = false := by
    obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
    rw [hSame _ (S.output_off_outcome i j .priorAbort)]
    rcases S.output_cases i j with ⟨q,hq⟩ | ⟨q,hq⟩
    · rw [hq]
      apply (hReady x hx).2
      rintro ⟨k,hk⟩
      exact (defect n).recordOff (.inr q) ⟨regularTagInputWire n k,hk⟩
    · rw [hq]
      apply (hReady x hx).2
      rintro ⟨k,hk⟩
      exact (continuation n).recordOff q ⟨regularTagInputWire n k,hk⟩
  have hDestBank (j : Fin 90) : (S.layout i).output j ∉ Set.range bank := by
    obtain ⟨q,hq⟩ | ⟨q,hq⟩ := S.output_cases i j
    · exact fun ⟨k,hk⟩ => hBankTail _ k (hk.trans hq)
    · exact fun ⟨k,hk⟩ => hBankTail _ k (hk.trans hq)
  have hDiagnosis (z : Qubits area) (hz : ψ₂ z ≠ 0) :=
    S.programCircuit_occupied_records i D C cap₀ t₀ cap₁ t₁ T₀ T₁ word₀ word₁
      (fun x => measured (x ∘ place) (x ∘ raw)) (fun x => selected (x ∘ place))
      hFit₀ hFit₁ hTime₀ hTime₁ hCap₀ hCap₁ rfl rfl
      (fun j ⟨k,hk⟩ => diagnosisWork_ne_continuationWork w₀ w₁ w₂ k j (bank.injective hk))
      (fun j ⟨k,hk⟩ => hPlaceBank j ⟨a k,hk⟩)
      (fun j ⟨k,hk⟩ => hDestBank j ⟨a k,hk⟩) (fun j ⟨k,hk⟩ => hDestBank j ⟨b k,hk⟩) ψ₁
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        exact ⟨fun j => (hSame _ (hBankTail _ (a j))).trans ((hReady x hx).1 (a j)),
          fun j => (hSame _ (hBankTail _ (b j))).trans ((hReady x hx).1 (b j)),hBlankPayload z hz⟩)
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        rw [show z ∘ T₀.source = x ∘ T₀.source from hAbortSrc x z hSame,hAbortSeed x z hSame,hAbortRaw x z hSame]
        exact hValue₀ x hx)
      (fun z hz => by
        obtain ⟨x,hx,hSame,_⟩ := hAbort z hz
        change f₁ (instantiate (z ∘ place) word₁) = _
        rw [hAbortSeed x z hSame]
        exact hValue₁ x hx) z hz
  have hOutSeed {z x : Qubits area}
      (hSame : ∀ j, j ∉ Set.range T₀.work → j ∉ Set.range T₁.work → j ∉ Set.range (S.layout i).output → z j = x j) :
      z ∘ place = x ∘ place := by
    funext j
    apply hSame _ (fun ⟨k,hk⟩ => hPlaceBank j ⟨a k,hk⟩) (fun ⟨k,hk⟩ => hPlaceBank j ⟨b k,hk⟩)
    rintro ⟨k,hk⟩
    rcases S.output_cases i k with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact hPlaceChart j ⟨_,hq.symm.trans hk⟩
    · exact hPlaceChart j ⟨_,hq.symm.trans hk⟩
  have hPolicyReady (z : Qubits area) (hz : ψ₂ z ≠ 0) :
      (∀ j, z (T₂.work j) = false) ∧ ∀ j, z (markedPolicyTarget n rounds extra i j) = false := by
    obtain ⟨u,hu,hSame,_,_⟩ := hDiagnosis z hz
    obtain ⟨x,hx,hEarlier,_⟩ := hAbort u hu
    constructor
    · intro j
      calc
        z (T₂.work j) = u (T₂.work j) := hSame _
          (fun ⟨k,hk⟩ => diagnosisWork_ne_policyWork w₀ w₁ w₂ k j (bank.injective hk))
          (fun ⟨k,hk⟩ => continuationWork_ne_policyWork w₀ w₁ w₂ k j (bank.injective hk))
          (fun ⟨k,hk⟩ => hDestBank k ⟨c j,hk.symm⟩)
        _ = x (T₂.work j) := hEarlier _ (hBankTail _ (c j))
        _ = false := (hReady x hx).1 _
    · intro j
      obtain ⟨w,hw,he⟩ := hControl j
      rw [he]
      have hBefore : e (outcome n w) ≠ old := by
        intro hh
        exact hPolicyOffOld ⟨j,he.trans hh⟩
      rw [hSame _ (fun ⟨k,hk⟩ => hBankTail _ (a k) hk) (fun ⟨k,hk⟩ => hBankTail _ (b k) hk)
        (fun ⟨k,hk⟩ => S.output_off_outcome i k w hk),hEarlier _ hBefore]
      exact hZeroOutcome x hx w (by rcases hw with rfl | rfl | rfl <;> decide)
  have hPolicyValue (z : Qubits area) (hz : ψ₂ z ≠ 0) :
      f₂ (instantiate (z ∘ T₂.source) word₂) = List.ofFn (markedPolicyRecord right (policy (z ∘ place))) := by
    obtain ⟨u,hu,hSame,_,_⟩ := hDiagnosis z hz
    obtain ⟨x,hx,hEarlier,_⟩ := hAbort u hu
    change f₂ (instantiate (z ∘ place) word₂) = _
    rw [hOutSeed hSame,hAbortSeed x u hEarlier]
    exact hValue₂ x hx
  obtain ⟨z,hz,hLast,hPolicy⟩ := markedPolicyProgramCircuit_occupied i port P T₂ word₂ right (policy ∘ (· ∘ place))
    hFit₂ hTime₂ hCap₂ rfl (fun j ⟨k,hk⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact hBankTail _ (c k) (hk.trans hw)) ψ₂ hPolicyReady hPolicyValue y hRun
  obtain ⟨u,hu,hMid,hDefect,hCont⟩ := hDiagnosis z hz
  obtain ⟨x,hx,hFirst,hAbortBit⟩ := hAbort u hu
  have hSeed₁ := hAbortSeed x u hFirst
  have hSeed₂ := hOutSeed hMid
  have hOutside (j : Fin area) (hBank : j ∉ Set.range bank) (hChart : j ∉ Set.range e) : y j = x j := by
    have hOut : j ∉ Set.range (S.layout i).output := by
      rintro ⟨k,hk⟩
      rcases S.output_cases i k with ⟨q,hq⟩ | ⟨q,hq⟩
      · exact hChart ⟨_,hq.symm.trans hk⟩
      · exact hChart ⟨_,hq.symm.trans hk⟩
    have hPol : j ∉ Set.range (markedPolicyTarget n rounds extra i) := by
      rintro ⟨k,hk⟩
      obtain ⟨w,_,hw⟩ := hControl k
      exact hChart ⟨_,hw.symm.trans hk⟩
    have hp : j ∉ Set.range T₂.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨c k,(hPWork k).symm.trans hk⟩
    have hd : j ∉ Set.range T₀.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨a k,(hDWork k).symm.trans hk⟩
    have hc : j ∉ Set.range T₁.work := by
      rintro ⟨k,hk⟩
      exact hBank ⟨b k,(hCWork k).symm.trans hk⟩
    have hb : j ≠ old := fun h => hChart ⟨outcome n .priorAbort,h.symm⟩
    calc
      y j = z j := hLast j hp hPol
      _ = u j := hMid j hd hc hOut
      _ = x j := hFirst j hb
  have hRaw₁ := hAbortRaw x u hFirst
  have hLastLocal (v : _) (hv : e v ∉ Set.range (markedPolicyTarget n rounds extra i)) : y (e v) = z (e v) :=
    hLast _ (fun ⟨k,hk⟩ => hBankTail _ (c k) hk) hv
  refine ⟨x,hx,funext fun j => hOutside _ (hPlaceBank j) (hPlaceChart j),
    funext fun j => hOutside _ (hRawBank j) (hRawChart j),?_,?_,?_,?_,hOutside⟩
  · intro q
    rw [hLastLocal _ (fun ⟨j,hj⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact defect_payload_off_outcome n q w (e.injective (hj.symm.trans hw))),hDefect q,hSeed₁,hRaw₁]
  · funext q
    change y (e ((continuation n).record q)) = _
    rw [hLastLocal _ (fun ⟨j,hj⟩ => by
      obtain ⟨w,_,hw⟩ := hControl j
      exact continuation_record_off_outcome n q w (e.injective (hj.symm.trans hw)))]
    exact (congrFun hCont q).trans (congrArg (fun v => (selected v).record q) hSeed₁)
  · exact hPolicy.trans (congrArg (markedPolicyRecord right ∘ policy) (hSeed₂.trans hSeed₁))
  · exact (hLastLocal _ hPolicyOffOld).trans
      ((hMid _ (fun ⟨k,hk⟩ => hBankTail _ (a k) hk) (fun ⟨k,hk⟩ => hBankTail _ (b k) hk) hGatherOffOld).trans hAbortBit)

/-- The current diagnosis reads the original first reply, on the
unmodified report embedding allocated by the scheduled source prepass. -/
noncomputable def scheduledReplyFormat {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    PlacedMarkedFormat i (formatPlace P.n original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
      (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂) reserved i) :=
  let base := baseWidth original rounds modes.length bits (Padded.width D.toTM2ComputableAux cap₀ t₀)
    (Padded.width C.toTM2ComputableAux cap₁ t₁) (Padded.width B.toTM2ComputableAux cap₂ t₂)
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  let ports := MarkedReplyPorts.scheduledPorts (time := time) P base M hWidth i false
  let raw := ports.report.trans (arenaTail P.n rounds (base+reserved))
  placedFormat (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw
    (MarkedReplyPorts.scheduledReport_off_formatterBase (time := time) P base M hWidth i false)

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
  let format := scheduledReplyFormat (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip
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

/-- At a fixed seed and raw history, every machine computation in the
actual formatter transports only classical spectator coordinates. -/
theorem placedFormat_spectatorAmplitude {n original rounds rawWidth reserved k : ℕ} {f₀ f₁ f₂ : Str → Str}
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (P : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (P.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (i : Fin rounds) (code : Str) (clip : ℕ) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width P.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let extra := base+reserved
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let bank := formatPlace n original rounds K bits w₀ w₁ w₂ reserved i
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    ∀ (raw : Fin rawWidth ↪ Fin area)
      (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds base reserved)) (live : Fin k ↪ Fin area),
    (∀ j, arenaTail n rounds extra j ∉ Set.range live) →
    (∀ j : Fin rounds, ∀ w, w ∉ Set.range (defect n).data → attemptPlacement n rounds extra j w ∉ Set.range live) →
    (∀ j, raw j ∉ Set.range live) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    ∀ x, (∀ j, x (bank j) = false) →
    ∃ y, (∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j) ∧
      ∀ φ, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
        bits C₀ d κ L modes i code clip raw hRaw).circuit) (Steane.spectatorAmplitude live x φ) =
        Steane.spectatorAmplitude live y φ := by
  intro K w₀ w₁ w₂ base extra area e bank word₀ word₁ word₂ raw hRaw live hTail hAttempt hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x hBlank
  let a := diagnosisWork w₀ w₁ w₂
  let b := continuationWork w₀ w₁ w₂
  let c := policyWork w₀ w₁ w₂
  let P₀ := diagnosisProgramLayout i raw hRaw
  let P₁ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i b
  let P₂ := formatProgramLayout (n := n) (original := original) (K := K) (bits := bits) (reserved := reserved) i c
  let work := (formatInBase original rounds K bits w₀ w₁ w₂ i).trans (coreWire base reserved)
  let S : MarkedFormatterPorts extra := {
    defect := outputPort D (a.trans work) hFit₀
    continuation := outputPort C (b.trans work) hFit₁
    disjoint := fun _ _ h => diagnosisWork_ne_continuationWork w₀ w₁ w₂ _ _ (work.injective h) }
  let G := S.layout (n := n) i
  let J := markedPolicyGather (n := n) i (outputPort P (c.trans work) hFit₂)
  let old := priorAbortPort n rounds extra i
  let x₁ := Function.update x old (xor (x old) (priorAbortRead i x))
  have hBankTail (j : Fin (formatWidth w₀ w₁ w₂)) : bank j = arenaTail n rounds extra (work j) := rfl
  have hBankLive (j : _) : bank j ∉ Set.range live := by rw [hBankTail]; exact hTail _
  have hBankChart (j : _) (u : _) : bank j ≠ e u := by
    rw [hBankTail]
    exact fun h => arenaTail_off_attempt n rounds extra i (work j) ⟨u,h.symm⟩
  have hOutcome (j : Fin rounds) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) :
      attemptPlacement n rounds extra j (outcome n w) ∉ Set.range live :=
    hAttempt j _ ((kept n).outcomeOff w hw)
  have hAbort : ∀ φ, runLayered (priorAbortLoad n rounds extra i) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live x₁ φ :=
    priorAbortLoad_spectatorAmplitude i live (fun j _ => hOutcome j .abortNext (by decide)) (hOutcome i .priorAbort (by decide)) x
  have hBlank₁ (j : _) : x₁ (bank j) = false := (Function.update_of_ne (hBankChart j _) _ _).trans (hBlank j)
  have hSource₀ (j : _) : P₀.source j ∉ Set.range live := by
    change Sum.elim (initialPlace n original rounds K bits w₀ w₁ w₂ reserved) raw (finSumFinEquiv.symm j) ∉ Set.range live
    rcases finSumFinEquiv.symm j with u | u
    · exact hTail _
    · exact hRawLive u
  obtain ⟨z₀,_,hRun₀⟩ := programCircuit_spectatorAmplitude D P₀ word₀ live x₁ hSource₀
    (fun j => hBankLive (a j)) (fun j => hBlank₁ (a j)) hTime₀ hCap₀
  let x₂ := Steane.replaceBits P₀.work x₁ z₀
  have hCWork (j : Fin w₁) : P₁.work j ∉ Set.range P₀.work := fun ⟨u,hu⟩ =>
    diagnosisWork_ne_continuationWork w₀ w₁ w₂ u j (bank.injective hu)
  have hBlank₂ (j : Fin w₁) : x₂ (P₁.work j) = false :=
    (Steane.replaceBits_outside _ _ _ _ (hCWork j)).trans (hBlank₁ (b j))
  obtain ⟨z₁,_,hRun₁⟩ := programCircuit_spectatorAmplitude C P₁ word₁ live x₂ (fun j => hTail _)
    (fun j => hBankLive (b j)) hBlank₂ hTime₁ hCap₁
  let x₃ := Steane.replaceBits P₁.work x₂ z₁
  let x₄ := NativeWireGather.gatherBasis G x₃
  have hGChart (j : Fin 90) : G.output j ∈ Set.range e := by
    obtain ⟨u,hu⟩ | ⟨u,hu⟩ := S.output_cases i j
    · exact ⟨(defect n).record (.inr u),hu.symm⟩
    · exact ⟨(continuation n).record u,hu.symm⟩
  have hGOut (j : Fin 90) : G.output j ∉ Set.range live := by
    obtain ⟨u,hu⟩ | ⟨u,hu⟩ := S.output_cases i j
    · rw [show G.output j = _ from hu]
      exact hAttempt i _ ((defect n).recordOff (.inr u))
    · have hOff : (continuation n).record u ∉ Set.range (defect n).data := by
        rintro ⟨v,hv⟩
        exact (continuation n).recordOff u ⟨v,hv⟩
      rw [show G.output j = _ from hu]
      exact hAttempt i _ hOff
  have hGp (j : Fin 90) : G.input j ∉ Set.range live := hTail _
  have hPWork₀ (j : Fin w₂) : P₂.work j ∉ Set.range P₀.work := fun ⟨u,hu⟩ =>
    diagnosisWork_ne_policyWork w₀ w₁ w₂ u j (bank.injective hu)
  have hPWork₁ (j : Fin w₂) : P₂.work j ∉ Set.range P₁.work := fun ⟨u,hu⟩ =>
    continuationWork_ne_policyWork w₀ w₁ w₂ u j (bank.injective hu)
  have hBlank₄ (j : Fin w₂) : x₄ (P₂.work j) = false := by
    have hOff : ¬∃ u, G.output u = P₂.work j := fun ⟨u,hu⟩ =>
      let ⟨v,hv⟩ := hGChart u
      hBankChart (c j) v (hu.symm.trans hv.symm)
    exact (NativeWireGather.gatherBasis_outside G x₃ _ hOff).trans
      ((Steane.replaceBits_outside _ _ _ _ (hPWork₁ j)).trans
        ((Steane.replaceBits_outside _ _ _ _ (hPWork₀ j)).trans (hBlank₁ (c j))))
  obtain ⟨z₂,_,hRun₂⟩ := programCircuit_spectatorAmplitude P P₂ word₂ live x₄ (fun j => hTail _)
    (fun j => hBankLive (c j)) hBlank₄ hTime₂ hCap₂
  let x₅ := Steane.replaceBits P₂.work x₄ z₂
  let y := NativeWireGather.gatherBasis J x₅
  have hJChart (j : Fin 3) : J.output j ∈ Set.range e := by
    obtain ⟨u,_,hu⟩ := markedPolicyTarget_cases i j
    exact ⟨outcome n u,hu.symm⟩
  have hJOut (j : Fin 3) : J.output j ∉ Set.range live := by
    obtain ⟨u,hu,hj⟩ := markedPolicyTarget_cases i j
    have hn : u ≠ .good := by rcases hu with rfl | rfl | rfl <;> decide
    rw [show J.output j = _ from hj]
    exact hOutcome i u hn
  refine ⟨y,?_,fun φ => ?_⟩
  · intro j hBank hLoc
    have hG : ¬∃ u, G.output u = j := fun ⟨u,hu⟩ => hLoc (hu ▸ hGChart u)
    have hJ : ¬∃ u, J.output u = j := fun ⟨u,hu⟩ => hLoc (hu ▸ hJChart u)
    exact (NativeWireGather.gatherBasis_outside J x₅ j hJ).trans
      ((Steane.replaceBits_outside P₂.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨c u,hu⟩)).trans
        ((NativeWireGather.gatherBasis_outside G x₃ j hG).trans
          ((Steane.replaceBits_outside P₁.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨b u,hu⟩)).trans
            ((Steane.replaceBits_outside P₀.work _ _ _ (fun ⟨u,hu⟩ => hBank ⟨a u,hu⟩)).trans
              (Function.update_of_ne (fun h => hLoc ⟨outcome n .priorAbort,h.symm⟩) _ _)))))
  · change runLayered (priorAbortLoad n rounds extra i ++
        (((programCircuit D cap₀ t₀ P₀ word₀ ++ programCircuit C cap₁ t₁ P₁ word₁) ++ NativeWireGather.circuit G) ++
          (programCircuit P cap₂ t₂ P₂ word₂ ++ NativeWireGather.circuit J))) (Steane.spectatorAmplitude live x φ) = _
    have hAppend (u v : Layered area) (ψ : QState area) :
        runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append ..
    simp only [hAppend,hAbort,hRun₀]
    let finish (ψ : QState area) := runLayered (NativeWireGather.circuit J)
      (runLayered (programCircuit P cap₂ t₂ P₂ word₂) ψ)
    calc
      _ = finish (runLayered (NativeWireGather.circuit G) (Steane.spectatorAmplitude live x₃ φ)) :=
        congrArg (fun ψ => finish (runLayered (NativeWireGather.circuit G) ψ)) (hRun₁ φ)
      _ = finish (Steane.spectatorAmplitude live x₄ φ) :=
        congrArg finish (NativeWireGather.run_spectatorAmplitude G live hGp hGOut x₃ φ)
      _ = runLayered (NativeWireGather.circuit J) (Steane.spectatorAmplitude live x₅ φ) :=
        congrArg (runLayered (NativeWireGather.circuit J)) (hRun₂ φ)
      _ = _ := NativeWireGather.run_spectatorAmplitude J live (fun j => hTail _) hJOut x₅ φ

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
