import Theorems.Lem_QSampVerif_NativeSourceScheduledRecords
import Theorems.Lem_QSampVerif_NativeMarkedActualFiber

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9200

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The actual scheduled extractor on a fixed occupied history has the
original selected native branch amplitude and carries the full spectators. -/
theorem scheduledFormatted_keptFiber {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (i : Fin rounds)
    (anchor : Fin rounds → Fin 9) (hd : d ≤ modes.length) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let e := attemptPlacement P.n rounds extra i
    let chart := (defect P.n).data.trans e
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let rawWidth := (markedOriginalStep P (2*i.val+false.toNat)).outW.length
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ j, M.time.eval (words j).length ≤ time) → (∀ j, (words j).length + time * pushMax M.tm.m ≤ cap) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → B.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax B.tm.m ≤ cap₂ →
    FormatWordSpec (original := original) (rawWidth := rawWidth) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip →
    let A := fun j => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let raw := (A i).firstPorts.report.trans (arenaTail P.n rounds extra)
    let ψ := runLayered (A i).formatRecord (runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val))
    ∀ x : Qubits area, ψ x ≠ 0 → ∀ (b : Bool) (label : Qubits 9) (z : Qubits (regularTagWidth P.n)),
    let decoded := readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip (x ∘ place) (x ∘ raw)
    let selected := readContinuation (original := original) S bits C₀ d κ L modes i (x ∘ place)
    let active := markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (x ∘ place)) 0
    let φ : QState P.n := fun v => ψ (Steane.replaceBits chart x (Steane.replaceBits (regularTagInputWire P.n) (fun _ => false) v))
    let a := (kept P.n).reportedBasis (x ∘ e) b
    let y := Steane.replaceBits (defect P.n).data (Steane.replaceBits (reentry P.n).answer a label) z
    runLayered (NativeMarkedKeepLayout.placedCircuit (extra := extra) i (A i).second (anchor i)) ψ (Steane.replaceBits e x y) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction (A i).second (anchor i)))
        (fun q => if q ∘ (retainedLabelLayout P.n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout P.n) label
            (runLayered (selected.word P.n) (MarkedKeepLayout.signedBranch (A i).second (anchor i) decoded active b φ)) q
          else 0) z := by
  intro K w₀ w₁ w₂ base reserved extra area e chart place rawWidth word₀ word₁ word₂ words hMsgTime hMsgCap hTime₀ hTime₁
    hTime₂ hCap₀ hCap₁ hCap₂ hWord A prepass raw ψ x hx b label z decoded selected active φ a y
  let formats := fun j : Fin rounds => scheduledReplyFormat (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁
    cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  have hBlank := scheduledFormatted_beforeKeep_blank (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip i anchor
  have hChart (j : Fin (regularTagWidth P.n)) : ∀ l ∈ (formats i).circuit, ∀ g ∈ l, historyMixingWire g ≠ some (chart j) :=
    placedFormat_chartTarget_free (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw (scheduledReport_off_formatterBase (time := time) P base M hWidth i false) j
  have hInit := scheduledBeforeExtraction_input P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth formats anchor i hChart x
  obtain ⟨hDefect,hContinuation,hControl,_⟩ := scheduledFirstFormat_occupied (original := original) reference right P M hWidth
    D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip i hd hMsgTime hMsgCap
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord formats anchor x hx
  have hActive : (x ∘ e) ((defect P.n).record (.inl 0)) = active := congrFun hControl 0
  have hRestrict : Steane.replaceBits e x (x ∘ e) = x := Steane.replaceBits_restrict e x
  have hr : ψ (Steane.replaceBits e x (x ∘ e)) ≠ 0 := by rwa [hRestrict]
  have hInput (v : Qubits (regularTagWidth P.n)) :
      ψ (Steane.replaceBits chart (Steane.replaceBits e x (x ∘ e)) v) = Steane.onRegister (regularTagInputWire P.n) φ v := by
    rw [hRestrict]
    exact hInit v
  have h := placedCircuit_occupied_fiber e (A i).second (anchor i) ψ hBlank x (x ∘ e) hr decoded
    (defectDispatchSettings_complete decoded) (fun _ => hDefect) φ hInput b selected hContinuation label z
  change runLayered (NativeMarkedKeepLayout.placedCircuit (extra := extra) i (A i).second (anchor i)) ψ
    (Steane.replaceBits e x y) = _ at h
  rw [hActive] at h
  exact h

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
