import Theorems.Lem_QSampVerif_NativeSourceScheduledClean
import Theorems.Lem_QSampVerif_NativeSourceFormatWords

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal source prefix and first original reply initialize the
actual machines with the valid source tape and their own ordered raw reply. -/
theorem scheduledFirstFormat_occupied {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (i : Fin rounds)
    (hd : d ≤ modes.length) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits w₀ w₁ w₂
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let e := attemptPlacement P.n rounds extra i
    let ports := scheduledPorts (time := time) P base M hWidth i false
    let raw := ports.report.trans (arenaTail P.n rounds extra)
    let rawWidth := (markedOriginalStep P (2*i.val+false.toNat)).outW.length
    let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
    let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := policyWord (original := original) bits C₀ d κ L modes i
    let measured := readDiagnosis (original := original) (rawWidth := rawWidth) S reference bits C₀ d κ L modes i code clip
    let selected := readContinuation (original := original) S bits C₀ d κ L modes i
    let policy := readPolicy (original := original) S bits C₀ d κ L modes i
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ j, M.time.eval (words j).length ≤ time) → (∀ j, (words j).length + time * pushMax M.tm.m ≤ cap) →
    D.time.eval word₀.length ≤ t₀ → C.time.eval word₁.length ≤ t₁ → B.time.eval word₂.length ≤ t₂ →
    word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ → word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ →
    word₂.length + t₂ * pushMax B.tm.m ≤ cap₂ →
    (∀ z : Qubits (MarkedSourcePrepass.width original rounds K bits + rawWidth),
      let x := z ∘ coreWire (MarkedSourcePrepass.width original rounds K bits) rawWidth
      validTape (original := original) (rounds := rounds) (K := K) (bits := bits) x →
      f₀ (instantiate z word₀) = markedDefectPayload (measured x (z ∘ packetWire (MarkedSourcePrepass.width original rounds K bits) rawWidth)) ∧
      f₁ (instantiate x word₁) = List.ofFn (selected x).record ∧
      f₂ (instantiate x word₂) = List.ofFn (markedPolicyRecord right (policy x))) →
    ∀ (formats : ∀ j : Fin rounds, PlacedMarkedFormat j ((work j).trans baseWire)) (anchor : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let ψ := runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val)
    let format := placedFormat (original := original) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂
      bits C₀ d κ L modes i code clip raw (scheduledReport_off_formatterBase (time := time) P base M hWidth i false)
    ∀ y : Qubits area, runLayered format.circuit ψ y ≠ 0 →
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (e ((defect P.n).record (.inr q))) =
        defectRecordBit (measured (y ∘ place) (y ∘ raw)) (.inr q)) ∧
      y ∘ e ∘ (continuation P.n).record = (selected (y ∘ place)).record ∧
      y ∘ markedPolicyTarget P.n rounds extra i = markedPolicyRecord right (policy (y ∘ place)) ∧
      ∃ x, ψ x ≠ 0 ∧ y ∘ place = x ∘ place ∧ y ∘ raw = x ∘ raw ∧
        y (priorAbortPort P.n rounds extra i) = priorAbortRead i x := by
  intro K w₀ w₁ w₂ base reserved extra area baseWire work place e ports raw rawWidth word₀ word₁ word₂ measured selected policy
    words hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord formats anchor A prepass ψ format y hy
  let size := MarkedSourcePrepass.width original rounds K bits
  let hRaw := scheduledReport_off_formatterBase (time := time) P base M hWidth i false
  have hRawChart (j : Fin rawWidth) : raw j ∉ Set.range e := arenaTail_off_attempt P.n rounds extra i (ports.report j)
  let bank := formatPlace P.n original rounds K bits w₀ w₁ w₂ reserved i
  let T := diagnosisProgramLayout (n := P.n) (original := original) (K := K) (bits := bits)
    (diagnosis := w₀) (continuation := w₁) (policy := w₂) (reserved := reserved) i raw hRaw
  have hSourceOff (j : Fin size) (k : Fin rawWidth) : place j ≠ raw k :=
    fun he => hRaw k ⟨initialInBase original rounds K bits w₀ w₁ w₂ j,he⟩
  have hReady (x : Qubits area) (hx : ψ x ≠ 0) : (∀ j, x (bank j) = false) ∧
      ∀ w, w ∉ Set.range (proverCore P.n) → x (e w) = false := by
    constructor
    · intro j
      by_contra h
      exact hx (scheduledFirstReply_formatBlank P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
        formats anchor i j x (Bool.eq_true_of_not_eq_false h))
    · intro w hw
      by_contra h
      exact hx (scheduledFirstReply_auxBlank P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
        formats anchor i w hw x (Bool.eq_true_of_not_eq_false h))
  have hValid (x : Qubits area) (hx : ψ x ≠ 0) :
      validTape (original := original) (rounds := rounds) (K := K) (bits := bits) (x ∘ place) :=
    scheduledFirstReply_initial_support P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth formats anchor i
      (validTape (original := original) (rounds := rounds) (K := K) (bits := bits))
      (scheduledCircuit_records P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth hd hMsgTime hMsgCap) x hx
  have hValues (x : Qubits area) (hx : ψ x ≠ 0) :
      f₀ (instantiate (x ∘ T.source) word₀) = markedDefectPayload (measured (x ∘ place) (x ∘ raw)) ∧
      f₁ (instantiate (x ∘ place) word₁) = List.ofFn (selected (x ∘ place)).record ∧
      f₂ (instantiate (x ∘ place) word₂) = List.ofFn (markedPolicyRecord right (policy (x ∘ place))) := by
    let z := x ∘ T.source
    have hSeed : z ∘ coreWire size rawWidth = x ∘ place := by
      funext j
      change x (T.source (coreWire size rawWidth j)) = x (place j)
      rw [show T.source (coreWire size rawWidth j) = place j from diagnosisSource_initial place raw hSourceOff j]
    have hLetter : z ∘ packetWire size rawWidth = x ∘ raw := by
      funext j
      change x (T.source (packetWire size rawWidth j)) = x (raw j)
      rw [show T.source (packetWire size rawWidth j) = raw j from diagnosisSource_raw place raw hSourceOff j]
    have h := hWord z
    change (validTape (z ∘ coreWire size rawWidth) → _) at h
    rw [hSeed,hLetter] at h
    exact h (hValid x hx)
  obtain ⟨x,hx,hSeed,hReply,hDefect,hCont,hPolicy,hAbort⟩ :=
    placedFormat_occupied (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw hRaw hRawChart measured selected policy right ψ
      hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hReady (fun x hx => (hValues x hx).1)
      (fun x hx => (hValues x hx).2.1) (fun x hx => (hValues x hx).2.2) y hy
  exact ⟨fun q => by rw [hSeed,hReply]; exact hDefect q,by rw [hSeed]; exact hCont,
    by rw [hSeed]; exact hPolicy,⟨x,hx,hSeed,hReply,hAbort⟩⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
