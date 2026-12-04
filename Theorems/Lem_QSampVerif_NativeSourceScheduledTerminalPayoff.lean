import Theorems.Lem_QSampVerif_NativeSourceScheduledObservedLaws

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 4650000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts MarkedRuntimeAttempt HonestSourceEval
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The logical terminal payoff uses the original protected coins and
the independently rounded mark and family entries on each retained rank. -/
noncomputable def nativeSourceHistoryCounterPayoff {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (pay : SourceCounters rounds modes.length d → ℝ) (x : NativeSourceHistoryInputs rounds modes.length bits) : ℝ :=
  ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
    pay (x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p) *
      bornWeight (nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) rounds p)

noncomputable def sourceHistoryAverage {original rounds K bits : ℕ} (d : ℕ)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) : ℝ :=
  rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
    ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ i, sourceTapeEntryWeight K bits d (z i)) *
      F (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
        (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)

private theorem sum_counterPayoff {Y C : Type*} [Fintype Y] [Fintype C] [DecidableEq C]
    (count : Y → C) (mass : Y → ℝ) (pay : C → ℝ) :
    (∑ y, pay (count y)*mass y) = ∑ c, pay c * ∑ y, if count y = c then mass y else 0 := by
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (count y)]
  · exact (if_pos rfl).symm
  · intro j _ hj
    exact if_neg (Ne.symm hj)
  · simp

private theorem weightedCounterAverage {Y C I H : Type*} [Fintype Y] [Fintype C] [DecidableEq C] [Fintype I] [Fintype H]
    (count : Y → C) (mass : Y → ℝ) (logical : I → H → C) (weight : I → H → ℝ) (a : ℝ) (pay : C → ℝ)
    (hMass : ∀ c, (∑ y, if count y = c then mass y else 0) =
      a*∑ i, ∑ h, if logical i h = c then weight i h else 0) :
    (∑ y, pay (count y)*mass y) = a*∑ i, ∑ h, pay (logical i h)*weight i h := by
  rw [sum_counterPayoff count mass pay]
  simp_rw [hMass]
  conv_lhs =>
    enter [2,c]
    rw [mul_left_comm]
  rw [← Finset.mul_sum]
  apply congrArg (a * ·)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_counterPayoff (logical i) (weight i) pay]
  simp_rw [Finset.mul_sum]

/-- A terminal payoff of the literal source circuit is exactly the same
payoff of the full logical marked replay, with its original tape law. -/
theorem scheduledFormatted_terminalPayoff {S : QFHEScheme} {rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (hdK : d ≤ modes.length) :
    let original := rounds*rspAttemptCoinWidth S κ L bits
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let message := scheduledHistoryMessage (original := original) S reference bits C₀ d κ L modes
    let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
    let word₀ := fun i : Fin rounds => diagnosisWord (original := original) (rawWidth := (A i).first.outW.length) bits C₀ d κ L modes i code clip
    let word₁ := fun i : Fin rounds => continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := fun i : Fin rounds => policyWord (original := original) bits C₀ d κ L modes i
    let words := scheduledWords original rounds bits w₀ w₁ w₂ C₀ d κ L modes
    (∀ i, M.time.eval (words i).length ≤ time) → (∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) →
    (∀ i, D.time.eval (word₀ i).length ≤ t₀) → (∀ i, C.time.eval (word₁ i).length ≤ t₁) → (∀ i, B.time.eval (word₂ i).length ≤ t₂) →
    (∀ i, (word₀ i).length + t₀ * pushMax D.tm.m ≤ cap₀) → (∀ i, (word₁ i).length + t₁ * pushMax C.tm.m ≤ cap₁) →
    (∀ i, (word₂ i).length + t₂ * pushMax B.tm.m ≤ cap₂) →
    (∀ i, FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip) →
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    (∀ x : Qubits area, runLayered prepass (zeroState area) x ≠ 0 → ∀ (i : Fin rounds) (b : Bool),
      let ports := scheduledPorts (time := time) P base M hWidth i b
      ∀ j, x (arenaTail P.n rounds extra (ports.tape (ports.bank.input j))) = (padEnc (message (x ∘ place) i b)).getD j.val false) →
    let X := scheduledFormattedTrajectory (S := S) (time := time) P original rounds M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor
    ∀ pay : SourceCounters rounds K d → ℝ,
      (∑ y : Qubits area, pay (X.counts rounds y)*‖X.state rounds y‖^2) =
        sourceHistoryAverage (original := original) d (nativeSourceHistoryCounterPayoff (bits := bits)
          S reference right P C₀ d κ L modes code clip anchor pay) := by
  intro original K w₀ w₁ w₂ base reserved extra area place message A word₀ word₁ word₂ words
    hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord prepass hMessage X pay
  obtain ⟨ready,log,hFair,hPrepared,hSeed,hKeepFair,hPath,hExpected,hStates⟩ :=
    scheduledFormattedPrefix_fairReplay (original := original) (time := time) reference right P M hWidth D C B
      cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip anchor message hdK
      hMsgTime hMsgCap hTime₀ hTime₁ hTime₂ hCap₀ hCap₁ hCap₂ hWord hMessage
  let format (j : Fin rounds) := scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let selectFair := ((fairCoins original rounds K bits).trans (initialInBase original rounds K bits w₀ w₁ w₂)).trans (coreWire base reserved)
  let fairWidth := protectedWidth original rounds bits+K*(bits+bits)
  let localSeed (s : Qubits fairWidth) := ready s ∘ place
  let seed (s : Qubits fairWidth) := nativeSourceHistoryInputs (original := original) (localSeed s)
  let a := uniformFactor^fairWidth
  let φ (s : Qubits fairWidth) (p : NativeArenaHistory (ScheduledHistoryReport P) rounds) :=
    nativeArenaHistoryKet ((seed s).step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) rounds p
  have hState : X.state rounds = ∑ s : Qubits fairWidth, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
      Steane.spectatorAmplitude (nativeArenaPrefixChart P.n rounds extra rounds le_rfl).live (log rounds le_rfl s p) (a • φ s p) :=
    hStates rounds le_rfl
  have hObs := scheduledCounter_effectAverage (S := S) (time := time) P M hWidth w₀ w₁ w₂ right (sourceFirstDecoder code)
    bits C₀ d κ L clip modes (fun j => (format j).circuit) anchor prepass rounds le_rfl localSeed selectFair
    (log rounds le_rfl) φ a (hSeed rounds le_rfl) (hKeepFair rounds le_rfl) (hPath rounds le_rfl) (hExpected rounds le_rfl) hState
  let F := nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay
  have hMass (c : SourceCounters rounds K d) :
      (∑ y : Qubits area, if X.counts rounds y = c then ‖X.state rounds y‖^2 else 0) =
        ‖a‖^2 * ∑ s : Qubits fairWidth, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
          if (seed s).counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p = c then bornWeight (φ s p) else 0 := by
    let _ : Decidable True := Classical.propDecidable True
    calc
      _ = ∑ y : Qubits area, if X.counts rounds y = c ∧ True then ‖X.state rounds y‖^2 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        split
        · rename_i h
          exact (@if_pos _ _ ⟨h,trivial⟩ ℝ _ _).symm
        · rename_i h
          exact (@if_neg _ _ (fun he => h he.1) ℝ _ _).symm
      _ = ‖a‖^2 * ∑ s : Qubits fairWidth, ∑ p : NativeArenaHistory (ScheduledHistoryReport P) rounds,
          if scheduledHistoryCounters S right (sourceFirstDecoder code) C₀ d κ L bits clip modes (localSeed s) p = c ∧ True
          then bornWeight (φ s p) else 0 := hObs.2 c (fun _ => True)
      _ = _ := by
        apply congrArg (‖a‖^2 * ·)
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro p _
        have hc := scheduledHistoryCounters_logical S right (sourceFirstDecoder code) C₀ d κ L bits clip modes (localSeed s) p
        split
        · rename_i h
          exact (@if_pos _ _ (hc.symm.trans h.1) ℝ _ _).symm
        · rename_i h
          exact (@if_neg _ _ (fun he => h ⟨hc.trans he,trivial⟩) ℝ _ _).symm
  let F := nativeSourceHistoryCounterPayoff (bits := bits) S reference right P C₀ d κ L modes code clip anchor pay
  have hWeighted := weightedCounterAverage (X.counts rounds) (fun y => ‖X.state rounds y‖^2)
    (fun s p => (seed s).counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p)
    (fun s p => bornWeight (φ s p)) (‖a‖^2) pay hMass
  change (∑ y : Qubits area, pay (X.counts rounds y)*‖X.state rounds y‖^2) = ‖a‖^2 * ∑ s : Qubits fairWidth, F (seed s) at hWeighted
  exact hWeighted.trans (scheduledFairInputs_average (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth hdK
    ready hFair hPrepared F)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
