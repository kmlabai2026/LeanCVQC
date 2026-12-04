import Theorems.Lem_QSampVerif_NativeSourceFormattedHistory
import Theorems.Lem_QSampVerif_NativeSourceFormatWords
import Theorems.Lem_QSampVerif_NativeMarkedHistoryStep

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- One full literal scheduled source attempt at a fixed tape and
earlier recorded history, with the exact original local branch operator. -/
theorem scheduledFormattedAttempt_recordedHistory {S : QFHEScheme} {original rounds cap time k : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (i : Fin rounds) (anchor : Fin 9) (core : Fin P.n ↪ Fin k) (hMono : StrictMono core) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let e := attemptPlacement P.n rounds extra i
    let bank := formatPlace P.n original rounds K bits w₀ w₁ w₂ reserved i
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let A := scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip anchor
    let word₀ := diagnosisWord (original := original) (rawWidth := A.first.outW.length) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → B.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax B.tm.m ≤ cap₂ →
    FormatWordSpec (original := original) (rawWidth := A.first.outW.length) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip →
    ∀ (live : Fin k ↪ Fin area) (hCore : core.trans live = arenaCore P.n rounds extra) (used : Set (Fin rounds))
      (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
      (msg₀ msg₁ : Str) (x : Qubits area),
    validTape (original := original) (rounds := rounds) (K := K) (bits := bits) (x ∘ place) →
    (∀ j, x (bank j) = false) → (∀ w, w ∉ Set.range (proverCore P.n) → x (e w) = false) →
    A.firstPorts.Prepared rounds msg₀ x → A.secondPorts.Prepared rounds msg₁ x →
    let E := nativeArenaChartExtension_attempt core live used hLive hCore i hi
    let firstRaw := A.firstPorts.report.trans (arenaTail P.n rounds extra)
    let secondRaw := A.secondPorts.report.trans (arenaTail P.n rounds extra)
    let decoded := readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip (x ∘ place)
    let selected := readContinuation (original := original) S bits C₀ d κ L modes i (x ∘ place)
    let policy := readPolicy (original := original) S bits C₀ d κ L modes i (x ∘ place)
    let active := markedPolicyRecord right policy 0
    ∃ formatted : Qubits A.first.outW.length → Qubits area,
      (∀ u w, w ∉ Set.range bank → w ∉ Set.range e → formatted u w = Steane.replaceBits firstRaw x u w) ∧
      (∀ u, formatted u ∘ markedPolicyTarget P.n rounds extra i = markedPolicyRecord right policy ∧
        formatted u (priorAbortPort P.n rounds extra i) = priorAbortRead i x) ∧
      ∀ φ, runLayered (A.circuit i) (Steane.spectatorAmplitude live x φ) =
        ∑ u : Qubits A.first.outW.length, ∑ p : Bool × Qubits 9, ∑ v : Qubits A.second.outW.length,
          let a := formatted u
          let log := Steane.replaceBits secondRaw (Steane.replaceBits e a (markedKeptRecord (a ∘ e) p.1 p.2)) v
          let χ := nativeMarkedReentryBranch (placeSourceRound core A.second) anchor (decoded u) active p.1 selected p.2
            (nativeChartResponse core A.first msg₀ φ u)
          Steane.spectatorAmplitude E.ambient log
            (nativeChartResponse (core.trans (regularTagInputWire k)) A.second msg₁ χ v) := by
  intro K w₀ w₁ w₂ base reserved extra area e bank place A word₀ word₁ word₂ hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂
    hSpec live hCore used hLive hi msg₀ msg₁ x hValid hBank hLocal hFirst hSecond E firstRaw secondRaw decoded selected policy active
  let T₀ := scheduledPorts (time := time) P base M hWidth i false
  let T₁ := scheduledPorts (time := time) P base M hWidth i true
  let tail := arenaTail P.n rounds extra
  let baseWire := markedFormatterBaseWire P.n rounds base reserved
  have hRawBase (j : Fin A.first.outW.length) : firstRaw j ∉ Set.range baseWire :=
    scheduledReport_off_formatterBase (time := time) P base M hWidth i false j
  have hRawSlot (j : Fin A.first.outW.length) : firstRaw j ∉ Set.range e := arenaTail_off_attempt P.n rounds extra i (T₀.report j)
  have hFirstSecond (j : Fin A.first.outW.length) : firstRaw j ∉ Set.range (T₁.placement rounds) :=
    scheduledRawReport_off_placedReply (time := time) P base M hWidth i i false true (by simp) j
  have hSeedRaw (u : Fin (width original rounds K bits)) (j : Fin A.first.outW.length) : place u ≠ firstRaw j :=
    fun h => hRawBase j ⟨initialInBase original rounds K bits w₀ w₁ w₂ u,h⟩
  let rawInput (u : Qubits A.first.outW.length) := Steane.replaceBits firstRaw x u
  let Prog := diagnosisProgramLayout (n := P.n) (original := original) (K := K) (bits := bits)
      (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i firstRaw hRawBase
  have hSeed (u : Qubits A.first.outW.length) : rawInput u ∘ place = x ∘ place := by
    funext j
    exact Steane.replaceBits_outside firstRaw _ _ _ (fun ⟨v,hv⟩ => hRawBase v
      ⟨initialInBase original rounds K bits w₀ w₁ w₂ j,hv.symm⟩)
  have hFormatter (u : Qubits A.first.outW.length) := by
    let z := rawInput u ∘ Prog.source
    have hLeft : z ∘ coreWire (width original rounds K bits) A.first.outW.length = x ∘ place := by
      funext j
      change rawInput u (Prog.source (coreWire (width original rounds K bits) A.first.outW.length j)) = x (place j)
      rw [show Prog.source (coreWire (width original rounds K bits) A.first.outW.length j) = place j from
        diagnosisSource_initial place firstRaw hSeedRaw j]
      exact congrFun (hSeed u) j
    have hRight : z ∘ packetWire (width original rounds K bits) A.first.outW.length = u := by
      funext j
      change rawInput u (Prog.source (packetWire (width original rounds K bits) A.first.outW.length j)) = u j
      rw [show Prog.source (packetWire (width original rounds K bits) A.first.outW.length j) = firstRaw j from
        diagnosisSource_raw place firstRaw hSeedRaw j]
      exact Steane.replaceBits_inside firstRaw _ _ j
    have hZ : validTape (original := original) (rounds := rounds) (K := K) (bits := bits)
        (z ∘ coreWire (width original rounds K bits) A.first.outW.length) := hLeft.symm ▸ hValid
    have hValue := hSpec z hZ
    rw [hLeft,hRight] at hValue
    have hBlankB (j : _) : rawInput u (bank j) = false :=
      (Steane.replaceBits_outside firstRaw _ _ _ (fun ⟨v,hv⟩ => hRawBase v
        ⟨formatInBase original rounds K bits w₀ w₁ w₂ i j,hv.symm⟩)).trans (hBank j)
    have hBlankC (w : Fin (NativeMarkedKeepLayout.width P.n)) (hw : w ∉ Set.range (proverCore P.n)) :
        rawInput u (e w) = false :=
      (Steane.replaceBits_outside firstRaw _ _ _ (fun ⟨v,hv⟩ => hRawSlot v ⟨w,hv.symm⟩)).trans (hLocal w hw)
    exact placedFormat_recordedHistory (n := P.n) (original := original) (reserved := reserved)
      D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip firstRaw hRawBase hRawSlot live used hLive hi
      (fun _ => nativeArenaChartSupport_tail hLive _) hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ (rawInput u) (decoded u) selected policy right
      hBlankB hBlankC hValue.1 (by rw [hSeed]; exact hValue.2.1) (by rw [hSeed]; exact hValue.2.2)
  choose formatted hFmt hFrame hReady hChart hDecoded hSelected hPolicy hAbort using hFormatter
  have hAbortBit (u : Qubits A.first.outW.length) : priorAbortRead i (rawInput u) = priorAbortRead i x :=
    priorAbortRead_agree i _ _ (fun j _ => Steane.replaceBits_outside _ _ _ _
      (fun ⟨v,hv⟩ => arenaTail_off_attempt P.n rounds extra j (T₀.report v) ⟨outcome P.n .abortNext,hv.symm⟩))
  have hActive (u : Qubits A.first.outW.length) : formatted u (e ((defect P.n).record (.inl 0))) = active := congrFun (hPolicy u) 0
  have hSecondReady (u : Qubits A.first.outW.length) (p : Bool × Qubits 9) :
      A.secondPorts.Prepared rounds msg₁ (Steane.replaceBits e (formatted u) (markedKeptRecord (formatted u ∘ e) p.1 p.2)) := by
    let out := Steane.replaceBits e (formatted u) (markedKeptRecord (formatted u ∘ e) p.1 p.2)
    have hAgreement (j : Fin extra) (hj : tail j ∈ Set.range (T₁.placement rounds)) : out (tail j) = x (tail j) := by
      have he : tail j ∉ Set.range e := arenaTail_off_attempt P.n rounds extra i j
      have hFr : tail j ∉ Set.range firstRaw := fun ⟨v,hv⟩ => hFirstSecond v (hv.symm ▸ hj)
      have hBank' : tail j ∉ Set.range bank := fun ⟨v,hv⟩ =>
        scheduledPorts_off_formatterBase (time := time) P base M hWidth i true
          (formatInBase original rounds K bits w₀ w₁ w₂ i v) (hv.symm ▸ hj)
      exact (Steane.replaceBits_outside e _ _ _ he).trans
        ((hFrame u _ hBank' he).trans (Steane.replaceBits_outside firstRaw _ _ _ hFr))
    exact ⟨fun j => (hAgreement _ ⟨_,T₁.placement_tape rounds (T₁.bank.input j)⟩).trans (hSecond.1 j),
      fun j => (hAgreement _ ⟨_,T₁.placement_tape rounds (T₁.bank.scratch j)⟩).trans (hSecond.2.1 j),
      fun j => (hAgreement _ ⟨_,T₁.placement_report rounds j⟩).trans (hSecond.2.2 j)⟩
  refine ⟨formatted,hFrame,fun u => ⟨hPolicy u,(hAbort u).trans (hAbortBit u)⟩,fun φ => ?_⟩
  have hRun := A.circuit_spectatorAmplitude i core hMono live hCore used hLive hi E msg₀ msg₁ x φ hFirst formatted decoded
    (fun _ => selected) (fun u => hFmt u _) hReady hChart (fun u _ => hDecoded u) hSelected hSecondReady
  refine hRun.trans (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ => ?_)
  let finish (b : Bool) := Steane.spectatorAmplitude E.ambient
    (Steane.replaceBits secondRaw (Steane.replaceBits e (formatted u) (markedKeptRecord (formatted u ∘ e) p.1 p.2)) v)
    (nativeChartResponse (core.trans (regularTagInputWire k)) A.second msg₁
      (nativeMarkedReentryBranch (placeSourceRound core A.second) anchor (decoded u) b p.1 selected p.2
        (nativeChartResponse core A.first msg₀ φ u)) v)
  change finish (formatted u (e ((defect P.n).record (.inl 0)))) = finish active
  exact congrArg finish (hActive u)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
