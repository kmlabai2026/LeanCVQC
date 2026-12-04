import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterWires
import Theorems.Lem_QSampVerif_NativeMarkedPrefixCounterPorts

set_option autoImplicit false
set_option maxRecDepth 13200
set_option maxHeartbeats 3550000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The same fixed counter machine reads each actual occupied scheduled
prefix through its original seed, mark, failure and abort ports. -/
theorem scheduledFormatted_counterMachine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ fCount : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id fCount,
    ∀ {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (input : Str) (V : ClassicalVerifier) (hClip : V.msgBound input = clip),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ j, M.time.eval (words j).length ≤ time) → (∀ j, (words j).length + time * pushMax M.tm.m ≤ cap) →
    (∀ i : Fin rounds,
      let rawWidth := (markedOriginalStep P (2*i.val+false.toNat)).outW.length
      let word₀ := diagnosisWord (original := original) (rawWidth := rawWidth) bits C₀ d κ L modes i code clip
      let word₁ := continuationWord (original := original) bits C₀ d κ L modes i
      let word₂ := policyWord (original := original) bits C₀ d κ L modes i
      D.time.eval word₀.length ≤ t₀ ∧ C.time.eval word₁.length ≤ t₁ ∧ B.time.eval word₂.length ≤ t₂ ∧
      word₀.length + t₀ * pushMax D.tm.m ≤ cap₀ ∧ word₁.length + t₁ * pushMax C.tm.m ≤ cap₁ ∧
      word₂.length + t₂ * pushMax B.tm.m ≤ cap₂ ∧
      FormatWordSpec (original := original) (rawWidth := rawWidth) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip) →
    let A := fun j => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let seed := ((originalCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans
      (coreWire base reserved)
    let tape := fun x : Qubits area => (tapeLayout original rounds K bits).read (x ∘ place)
    let marksInArena := fun j => coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ (marks original rounds K bits j))
    let zeroInArena := coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ (zeroWire original rounds K bits))
    let count := nativeMarkedRunCounters (S := S) A (sourceFirstDecoder code) C₀ d κ L bits clip modes seed tape
    ∀ t ≤ rounds, ∀ y, prefixState A prepass t y ≠ 0 →
      fCount (instantiate y (markedPrefixCounterWord A t C₀ d κ L bits clip modes seed marksInArena zeroInArena code input)) =
        rspMarkedCounterWord (min K (count t y).keeps.val) (count t y).tests.val (count t y).wins.val
          (count t y).marks.val (count t y).failures.val (count t y).aborted := by
  obtain ⟨fCount,MCount,hMachine⟩ := markedPrefixCounterWord_machine hS
  refine ⟨fCount,MCount,?_⟩
  intro original rounds cap time f f₀ f₁ f₂ reference right P M MFinite hWidth D DFinite C CFinite B BFinite
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor input V hClip hC hd hdK
    K w₀ w₁ w₂ base reserved extra area words hMsgTime hMsgCap hFormat A prepass place seed tape marksInArena zeroInArena count t ht y hy
  let formats (i : Fin rounds) := scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip
  have hMarks := scheduledPrefix_counterInputs (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth hdK hMsgTime hMsgCap
    formats anchor t y hy
  have hWires := scheduledFormatted_counterWires (original := original) (time := time) reference right P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor hdK hMsgTime hMsgCap hFormat t ht y hy
  exact hMachine A t C₀ d κ L bits clip modes seed marksInArena zeroInArena code input V hClip ht y (tape y)
    hC hd hdK hMarks.1 hMarks.2 hWires.1 hWires.2

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
