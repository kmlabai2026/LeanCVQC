import Theorems.Lem_QSampVerif_NativeSourceScheduledFormat
import Theorems.Lem_QSampVerif_NativeSourceArenaChart

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The fixed-history formatter produces the three exact logical records
and the previous abort while preserving the complete live chart. -/
theorem placedFormat_recordedHistory {n original rounds rawWidth reserved k : ℕ} {f₀ f₁ f₂ : Str → Str}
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
      (_hRawChart : ∀ j, raw j ∉ Set.range e) (live : Fin k ↪ Fin area) (used : Set (Fin rounds)),
    nativeArenaChartSupport live used → i ∉ used → (∀ j, raw j ∉ Set.range live) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → P.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax P.tm.m ≤ cap₂ →
    ∀ (x : Qubits area) (decoded : DefectSetting) (selected : MarkedContinuationSetting)
      (policy : SourceSubstitution SourceDefectFamily) (right : Bool),
    let source₀ := (diagnosisProgramLayout (n := n) (original := original) (K := K) (bits := bits)
      (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw).source
    (∀ j, x (bank j) = false) → (∀ w, w ∉ Set.range (proverCore n) → x (e w) = false) →
    f₀ (instantiate (x ∘ source₀) word₀) = markedDefectPayload decoded →
    f₁ (instantiate (x ∘ place) word₁) = List.ofFn selected.record →
    f₂ (instantiate (x ∘ place) word₂) = List.ofFn (markedPolicyRecord right policy) →
    ∃ y : Qubits area,
      (∀ φ, runLayered ((placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
        bits C₀ d κ L modes i code clip raw hRaw).circuit) (Steane.spectatorAmplitude live x φ) =
          Steane.spectatorAmplitude live y φ) ∧
      (∀ j, j ∉ Set.range bank → j ∉ Set.range e → y j = x j) ∧
      (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y (e w) = false) ∧
      (∀ j, j ∉ Set.range (regularTagInputWire n) → y (e ((defect n).data j)) = false) ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (e ((defect n).record (.inr q))) = defectRecordBit decoded (.inr q)) ∧
      y ∘ e ∘ (continuation n).record = selected.record ∧
      y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right policy ∧
      y (priorAbortPort n rounds extra i) = priorAbortRead i x := by
  intro K w₀ w₁ w₂ base extra area e bank place word₀ word₁ word₂ raw hRaw hRawChart live used hLive hi hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x decoded selected policy right source₀ hWork hLocal hVal₀ hVal₁ hVal₂
  classical
  let fmt := (placedFormat D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw).circuit
  let F := basisAmplitudes (x ∘ live)
  obtain ⟨y,hSame,hRun⟩ := placedFormat_spectatorAmplitude (n := n) (original := original) (reserved := reserved)
    D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw live
    (nativeArenaChartSupport_tail hLive) (nativeArenaChartSupport_record hLive) hRawLive
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ x hWork
  let y' := Steane.replaceBits live y (x ∘ live)
  have hOutput : runLayered fmt (basisAmplitudes x) = Steane.spectatorAmplitude live y F :=
    (congrArg (runLayered fmt) (Steane.spectatorAmplitude_basis live x).symm).trans (hRun F)
  have hOff (j : Fin area) (hj : j ∉ Set.range live) : y' j = y j := Steane.replaceBits_outside _ _ _ j hj
  have hy' : runLayered fmt (basisAmplitudes x) y' ≠ 0 := by
    rw [hOutput,Steane.spectatorAmplitude_apply,if_pos hOff]
    have hRead : y' ∘ live = x ∘ live := funext (Steane.replaceBits_inside _ _ _)
    rw [hRead]
    simp [F,basisAmplitudes]
  have hIn (z : Qubits area) (hz : basisAmplitudes x z ≠ 0) : z = x := by
    by_contra h
    exact hz (if_neg h)
  obtain ⟨z,hz,_,_,hD,hC,hP,hOld,_⟩ := placedFormat_occupied (n := n) (original := original) (reserved := reserved)
    D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw hRawChart
    (fun _ _ => decoded) (fun _ => selected) (fun _ => policy) right (basisAmplitudes x)
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ (fun z hz => hIn z hz ▸ ⟨hWork,hLocal⟩)
    (fun z hz => hIn z hz ▸ hVal₀) (fun z hz => hIn z hz ▸ hVal₁) (fun z hz => hIn z hz ▸ hVal₂) y' hy'
  have hOldInput : z = x := hIn z hz
  have hSlotOff (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (proverCore n)) : e w ∉ Set.range live := by
    by_cases hd : w ∈ Set.range (defect n).data
    · obtain ⟨u,rfl⟩ := hd
      exact nativeArenaChartSupport_fresh hLive i hi u (fun ⟨v,hv⟩ => hw ⟨v,congrArg (defect n).data hv⟩)
    · exact nativeArenaChartSupport_record hLive i w hd
  have hOriginalBlank (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (proverCore n)) :
      ∀ z : Qubits area, z (e w) = true → basisAmplitudes x z = 0 := by
    intro z hz
    by_contra hn
    exact Bool.false_ne_true ((hLocal w hw).symm.trans ((hIn z hn) ▸ hz))
  have hReady (w : Fin (NativeMarkedKeepLayout.width n)) (hCore : w ∉ Set.range (proverCore n)) (hFormat : w ∉ formatRecordWires n) :
      y (e w) = false := by
    have hTargets (l : List (Instr area)) (hl : l ∈ fmt) (g : Instr area) (hg : g ∈ l) : historyMixingWire g ≠ some (e w) := by
      intro hm
      obtain ⟨j,hj⟩ | ⟨w',hw',he⟩ := placedFormat_targets (n := n) (original := original) (reserved := reserved)
        D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw l hl g hg _ hm
      · exact arenaTail_off_attempt n rounds extra i (coreWire base reserved (formatInBase original rounds K bits w₀ w₁ w₂ i j))
          ⟨w,hj.symm⟩
      · exact hFormat (e.injective he ▸ hw')
    by_contra hy
    exact hy' (runLayered_blank_targets fmt (e w) hTargets (basisAmplitudes x) (hOriginalBlank w hCore) y'
      ((hOff _ (hSlotOff w hCore)).trans (Bool.eq_true_of_not_eq_false hy)))
  refine ⟨y,hRun,hSame,hReady,?_,?_,?_,?_,?_⟩
  · intro j hj
    let w := (defect n).data j
    have hCore : w ∉ Set.range (proverCore n) := fun ⟨u,hu⟩ => hj ⟨u,(defect n).data.injective hu⟩
    have hTargets := placedFormat_chartTarget_free (n := n) (original := original) (reserved := reserved)
      D C P cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw j
    by_contra hy
    exact hy' (runLayered_blank_targets fmt (e w) hTargets (basisAmplitudes x) (hOriginalBlank w hCore) y'
      ((hOff _ (hSlotOff w hCore)).trans (Bool.eq_true_of_not_eq_false hy)))
  · intro q
    exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((defect n).recordOff (.inr q)))).symm.trans (hD q)
  · funext j
    exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((continuation n).recordOff j))).symm.trans (congrFun hC j)
  · funext j
    obtain ⟨w,hw,he⟩ := markedPolicyTarget_cases i j
    have hn : w ≠ .good := by rcases hw with rfl | rfl | rfl <;> decide
    have h := nativeArenaChartSupport_record hLive i _ ((kept n).outcomeOff w hn)
    exact (hOff _ (he.symm ▸ h)).symm.trans (congrFun hP j)
  · exact (hOff _ (nativeArenaChartSupport_record hLive i _ ((kept n).outcomeOff .priorAbort (by decide)))).symm.trans
      (hOld.trans (congrArg (priorAbortRead i) hOldInput))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
