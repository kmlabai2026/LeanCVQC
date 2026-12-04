import Theorems.Lem_QSampVerif_NativeSourceScheduledCounterUpdates
import Theorems.Lem_QSampVerif_NativeSourceScheduledReadback
import Theorems.Lem_QSampVerif_RSPNativeCounterReadback

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Every occupied prefix of the literal scheduled source experiment
contains the exact counted failure and abort wires of the original log. -/
theorem scheduledFormatted_counterWires {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hd : d ≤ modes.length) :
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
    ∀ t ≤ rounds, ∀ y, prefixState A prepass t y ≠ 0 →
      CounterWiresCorrect (S := S) A (HonestSourceEval.sourceFirstDecoder code) C₀ d κ L bits clip modes seed tape t y := by
  intro K w₀ w₁ w₂ base reserved extra area words hMsgTime hMsgCap hBounds A prepass place seed tape
  apply prefixCounterWiresCorrect_of_updates (S := S) A prepass (HonestSourceEval.sourceFirstDecoder code) C₀ d κ L bits clip
    modes seed tape right
  intro i y hy
  let formats := fun j : Fin rounds => scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let work := formatInBase original rounds K bits w₀ w₁ w₂ i
  let seedInBase := initialInBase original rounds K bits w₀ w₁ w₂
  obtain ⟨hTime₀,hTime₁,hTime₂,hCap₀,hCap₁,hCap₂,hWord⟩ := hBounds i
  obtain ⟨x,hx,hSide,hFailure,hAbort,hSame⟩ := scheduledFormatted_counterUpdate (original := original) reference right
    P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip i anchor hd
    hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord y hy
  obtain ⟨hSeed,hOlder⟩ := scheduledPriorReadouts_agree (time := time) P base M hWidth i work seedInBase
    (initialInBase_off_formatInBase original rounds K bits w₀ w₁ w₂ i) clip (fun j => (formats j).circuit) anchor x y hSame
  have hPlace : y ∘ place = x ∘ place := hSeed
  have hSeedWord : List.ofFn (y ∘ arenaTail P.n rounds extra ∘ seed) = List.ofFn (x ∘ arenaTail P.n rounds extra ∘ seed) :=
    congrArg (fun u : Qubits (MarkedSourcePrepass.width original rounds K bits) =>
      List.ofFn (u ∘ originalCoins original rounds K bits)) hPlace
  have hPolicy : readPolicy S bits C₀ d κ L modes i (y ∘ place) =
      rspIndexedMarkedPolicy C₀ d modes
        (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (y ∘ arenaTail P.n rounds extra ∘ seed))) (tape y) i.val := rfl
  have hIndex : (⟨i.val,i.isLt⟩ : Fin rounds) = i := Fin.ext rfl
  let e := attemptPlacement P.n rounds extra i
  change y (e (outcome P.n .expectedBad)) = markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (y ∘ place)) 2 at hSide
  change y (e (outcome P.n .failure)) =
    (markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (y ∘ place)) 0 && !(y (e (kept P.n).history))) at hFailure
  change y (e (outcome P.n .abortNext)) = (priorAbortRead i x ||
    ((markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (y ∘ place)) 0 &&
      (y (e (kept P.n).history) == markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (y ∘ place)) 2)) ||
      markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (y ∘ place)) 1)) at hAbort
  rw [hPolicy] at hSide hFailure hAbort
  refine ⟨x,hx,hSeedWord,congrArg (tapeLayout original rounds K bits).read hPlace,hOlder,?_,?_,?_⟩
  · simpa only [outcomeRead,dif_pos i.isLt,hIndex] using hSide
  · simpa only [outcomeRead,goodHistoryRead,dif_pos i.isLt,hIndex] using hFailure
  · simpa only [outcomeRead,goodHistoryRead,dif_pos i.isLt,hIndex] using hAbort

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
