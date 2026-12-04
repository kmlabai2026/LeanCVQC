import Theorems.Lem_QSampVerif_NativeSourceScheduledRecords
import Theorems.Lem_QSampVerif_NativeMarkedRuntimeReport

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal scheduled attempt writes the stopped outcome according
to its own policy and the copied sign. The occupied predecessor retains
every external coordinate outside the two replies and the current work. -/
theorem scheduledFormatted_counterUpdate {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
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
    let bank := formatPlace P.n original rounds K bits w₀ w₁ w₂ reserved i
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let e := attemptPlacement P.n rounds extra i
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
    ∀ y : Qubits area, prefixState A prepass (i.val+1) y ≠ 0 →
    let policy := markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (y ∘ place))
    let sign := y (e (kept P.n).history)
    ∃ x, prefixState A prepass i.val x ≠ 0 ∧
      y (e (outcome P.n .expectedBad)) = policy 2 ∧
      y (e (outcome P.n .failure)) = (policy 0 && !sign) ∧
      y (e (outcome P.n .abortNext)) = (priorAbortRead i x || ((policy 0 && (sign == policy 2)) || policy 1)) ∧
      ∀ j, j ∉ Set.range e → j ∉ Set.range bank → j ∉ Set.range ((A i).firstPorts.placement rounds) →
        j ∉ Set.range ((A i).secondPorts.placement rounds) → y j = x j := by
  intro K w₀ w₁ w₂ base reserved extra area bank place e rawWidth word₀ word₁ word₂ words hMsgTime hMsgCap
    hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord A prepass y hy policy sign
  let formats := fun j : Fin rounds => scheduledReplyFormat (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
    hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let first := (A i).firstPorts.circuit rounds
  let input := prefixState A prepass i.val
  let raw := (A i).firstPorts.report.trans (arenaTail P.n rounds extra)
  let formatted := runLayered (formats i).circuit (runLayered first input)
  have hBlank (x : Qubits area) (hx : formatted x ≠ 0) (w : Fin (NativeMarkedKeepLayout.width P.n))
      (hCore : w ∉ Set.range (proverCore P.n)) (hOff : w ∉ formatRecordWires P.n) : x (e w) = false := by
    have hInitial := scheduledFirstReply_auxBlank P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth formats anchor i w hCore
    have hTargets (l : List (Instr area)) (hl : l ∈ (formats i).circuit) (g : Instr area) (hg : g ∈ l) :
        historyMixingWire g ≠ some (e w) := by
      intro hm
      rcases placedFormat_targets (n := P.n) (original := original) (reserved := reserved) D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
          hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip raw
          (scheduledReport_off_formatterBase (time := time) P base M hWidth i false) l hl g hg (e w) hm with
        ⟨j,hj⟩ | ⟨w',hw',he⟩
      · exact arenaTail_off_attempt P.n rounds extra i (coreWire base reserved (formatInBase original rounds K bits w₀ w₁ w₂ i j))
          ⟨w,hj.symm⟩
      · exact hOff (e.injective he ▸ hw')
    by_contra ht
    exact hx (runLayered_blank_targets (formats i).circuit (e w) hTargets (runLayered first input) hInitial x
      (Bool.eq_true_of_not_eq_false ht))
  rw [prefixState_succ A prepass i.val i.isLt,circuit_run] at hy
  obtain ⟨z,hz,hFailure,hAbort,hSide,hAfter⟩ := (A i).completeReported_occupied i formatted hBlank y hy
  obtain ⟨_,_,hPolicy,a,ha,_,_,hPrior,hFormats⟩ :=
    scheduledFirstFormat_occupied (original := original) reference right P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip i hd hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂
      hWord formats anchor z hz
  let firstPlace := (A i).firstPorts.placement rounds
  obtain ⟨r,hr⟩ := embedded_occupied firstPlace _ input a ha
  let x := Steane.replaceBits firstPlace a r
  have hSeed : z ∘ place = y ∘ place := by
    funext j
    apply Eq.symm
    apply hAfter
    · exact arenaTail_off_attempt P.n rounds extra i (coreWire base reserved (initialInBase original rounds K bits w₀ w₁ w₂ j))
    · exact scheduledPorts_off_formatterBase (time := time) P base M hWidth i true (initialInBase original rounds K bits w₀ w₁ w₂ j)
  have hPolicyBit (j : Fin 3) : z (markedPolicyTarget P.n rounds extra i j) = policy j := by
    have h := congrFun hPolicy j
    change z (markedPolicyTarget P.n rounds extra i j) =
      (markedPolicyRecord right (readPolicy S bits C₀ d κ L modes i (z ∘ place))) j at h
    rwa [hSeed] at h
  have hOld : priorAbortRead i a = priorAbortRead i x := by
    apply priorAbortRead_agree
    intro old hOld
    have hOff : outcome P.n .abortNext ∉ Set.range (proverCore P.n) :=
      fun ⟨j,hj⟩ => (kept P.n).outcomeOff .abortNext (by decide) ⟨regularTagInputWire P.n j,hj⟩
    exact (Steane.replaceBits_outside _ _ _ _ ((A i).firstPorts.placement_off_aux old _ hOff)).symm
  refine ⟨x,hr,hSide.trans (hPolicyBit 2),?_,?_,fun j hj hb hf hs => ?_⟩
  · exact hFailure.trans (congrArg (fun b => b && !sign) (hPolicyBit 0))
  · rw [hAbort]
    change (z (priorAbortPort P.n rounds extra i) || ((z (markedPolicyTarget P.n rounds extra i 0) &&
      (sign == z (markedPolicyTarget P.n rounds extra i 2))) || z (markedPolicyTarget P.n rounds extra i 1))) = _
    rw [hPrior,hOld,hPolicyBit 0,hPolicyBit 2,hPolicyBit 1]
  · exact (hAfter j hj hs).trans ((hFormats j hb hj).trans (Steane.replaceBits_outside _ _ _ _ hf).symm)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
