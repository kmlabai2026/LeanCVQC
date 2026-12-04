import Theorems.Lem_QSampVerif_NativeSourceScheduledHistoryStep
import Theorems.Lem_QSampVerif_NativeSourceScheduledHistoryFrame
import Theorems.Lem_QSampVerif_NativeSourceReplyPlacement
import Theorems.Lem_QSampVerif_NativeSourceArenaPrefixChart
import Theorems.Lem_QSampVerif_NativeArenaChronologicalHistory

set_option autoImplicit false
set_option maxRecDepth 11500
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open MarkedRuntimeAttempt
open Turing BoundedStackExecution E261Clock
open scoped BigOperators Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

abbrev ScheduledHistoryReport (P : Prover) (j : ℕ) : Type :=
  NativeArenaAttemptReport (markedOriginalStep P (2*j)).outW.length (markedOriginalStep P (2*j+1)).outW.length

noncomputable def scheduledHistoryRead {rounds cap time : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    (j : ℕ) → Qubits (arenaWidth P.n rounds extra) → ScheduledHistoryReport P j :=
  fun j x => if hj : j < rounds then
    let i : Fin rounds := ⟨j,hj⟩
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let tail := arenaTail P.n rounds extra
    let first := scheduledPorts (time := time) P base M hWidth i false
    let second := scheduledPorts (time := time) P base M hWidth i true
    nativeArenaAttemptRead (attemptPlacement P.n rounds extra i) (first.report.trans tail) (second.report.trans tail) x
  else (fun _ => false,(false,fun _ => false),fun _ => false)

/-- The logical ket update is determined by the original request,
diagnosis, and stopped policy on the protected seed. -/
noncomputable def scheduledHistoryKetStep {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (message : Fin rounds → Bool → Str)
    (seed : Qubits (width original rounds modes.length bits)) (j : ℕ) (report : ScheduledHistoryReport P j)
    (ψ : QState (nativeSourceWidth P.n j)) : QState (nativeSourceWidth P.n (j+1)) :=
  if hj : j < rounds then
    let i : Fin rounds := ⟨j,hj⟩
    let first := markedOriginalStep P (2*j)
    let second := markedOriginalStep P (2*j+1)
    let core := nativeSourceLiveCore P.n j
    let decoded := readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip seed report.1
    let selected := readContinuation (original := original) S bits C₀ d κ L modes i seed
    let active := markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i seed) 0
    nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) decoded active report.2.1.1 selected (message i true)
      report.2.1.2 (report.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
      (nativeChartResponse core first (message i false) ψ report.1)
  else 0

/-- The original scheduled marked circuit replays each recorded prefix
on the exact logical source kets, for one initialized private seed. -/
theorem scheduledFormattedPrefix_history {S : QFHEScheme} {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (reference : Question 9) (right : Bool) (P : Prover)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (message : Fin rounds → Bool → Str) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let _tail := arenaTail P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits w₀ w₁ w₂
    let bank := formatPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let place := initialPlace P.n original rounds K bits w₀ w₁ w₂ reserved
    let A := fun i => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes i code clip (anchor i)
    let word₀ := fun i : Fin rounds => diagnosisWord (original := original) (rawWidth := (A i).first.outW.length) bits C₀ d κ L modes i code clip
    let word₁ := fun i : Fin rounds => continuationWord (original := original) bits C₀ d κ L modes i
    let word₂ := fun i : Fin rounds => policyWord (original := original) bits C₀ d κ L modes i
    (∀ i, D.time.eval (word₀ i).length ≤ t₀) → (∀ i, C.time.eval (word₁ i).length ≤ t₁) → (∀ i, B.time.eval (word₂ i).length ≤ t₂) →
    (∀ i, (word₀ i).length + t₀ * pushMax D.tm.m ≤ cap₀) → (∀ i, (word₁ i).length + t₁ * pushMax C.tm.m ≤ cap₁) →
    (∀ i, (word₂ i).length + t₂ * pushMax B.tm.m ≤ cap₂) →
    (∀ i, FormatWordSpec (original := original) (rawWidth := (A i).first.outW.length) S reference right f₀ f₁ f₂ bits C₀ d κ L modes i code clip) →
    ∀ x : Qubits area, validTape (original := original) (rounds := rounds) (K := K) (bits := bits) (x ∘ place) →
    (∀ j, x (arenaCore P.n rounds extra j) = false) → (∀ i j, x (bank i j) = false) →
    (∀ i j, x (attemptPlacement P.n rounds extra i j) = false) →
    (∀ i b, (scheduledPorts (time := time) P base M hWidth i b).Prepared rounds (message i b) x) →
    let touched := scheduledHistoryTouched (time := time) P base M hWidth (fun j => (work j).trans baseWire)
    let read := scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth
    let next := scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor message (x ∘ place)
    let live := fun t ht => (nativeArenaPrefixChart P.n rounds extra t ht).live
    let expected := fun i => markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (x ∘ place)) 2
    ∃ log : ∀ t, t ≤ rounds → NativeArenaHistory (ScheduledHistoryReport P) t → Qubits area,
      (∀ t ht p u, (∀ i : Fin rounds, i.val < t → u ∉ touched i) → log t ht p u = x u) ∧
      (∀ t ht p (i : Fin rounds), i.val < t → log t ht p (attemptPlacement P.n rounds extra i (outcome P.n .expectedBad)) = expected i) ∧
      (∀ t ht p, nativeArenaHistoryRead read (log t ht p) t = p) ∧
      ∀ t ht, runLayered (prefixCircuit A [] t) (basisAmplitudes x) =
        ∑ p : NativeArenaHistory (ScheduledHistoryReport P) t, Steane.spectatorAmplitude (live t ht) (log t ht p)
          (nativeArenaHistoryKet next (zeroState P.n) t p) := by
  intro K w₀ w₁ w₂ base reserved extra area tail baseWire work bank place A word₀ word₁ word₂ hTime₀ hTime₁ hTime₂
    hCap₀ hCap₁ hCap₂ hWord x hValid hCoreBlank hBank hLocal hPrepared touched read next live expected
  classical
  let valid (t : ℕ) (y : Qubits area) := (∀ u, (∀ i : Fin rounds, i.val < t → u ∉ touched i) → y u = x u) ∧
    ∀ i : Fin rounds, i.val < t → y (attemptPlacement P.n rounds extra i (outcome P.n .expectedBad)) = expected i
  have hInitial : valid 0 x := ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hStart : Steane.spectatorAmplitude (live 0 (Nat.zero_le _)) x (zeroState P.n) = basisAmplitudes x := by
    have hCore : x ∘ arenaCore P.n rounds extra = fun _ => false := funext hCoreBlank
    change Steane.spectatorAmplitude (arenaCore P.n rounds extra) x (basisAmplitudes (fun _ => false)) = _
    rw [← hCore,Steane.spectatorAmplitude_basis]
  have hStep (i : Fin rounds) (y : Qubits area) (hy : valid i.val y) :
      ∃ z : ScheduledHistoryReport P i.val → Qubits area, (∀ r, valid (i.val+1) (z r)) ∧
        (∀ r, read i.val (z r) = r) ∧ (∀ r j, j < i.val → read j (z r) = read j y) ∧
        ∀ φ, runLayered ((A i).circuit i) (Steane.spectatorAmplitude (live i.val i.isLt.le) y φ) =
          ∑ r, Steane.spectatorAmplitude (live (i.val+1) i.isLt) (z r) (next i.val r φ) := by
    let core := nativeSourceLiveCore P.n i.val
    let prev := nativeArenaPrefixChart P.n rounds extra i.val i.isLt.le
    let e := attemptPlacement P.n rounds extra i
    let r₀ := (A i).firstPorts.report.trans tail
    let r₁ := (A i).secondPorts.report.trans tail
    obtain ⟨hSeed,hWork,hSlot,hReply⟩ := scheduledHistoryFrame_current (time := time) P original bits w₀ w₁ w₂ modes M hWidth i x y hy.1
    obtain ⟨formatted,hFrame,hControl,hRun⟩ := scheduledFormattedAttempt_recordedHistory (original := original) (time := time)
      reference right P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes code clip i (anchor i)
      core (nativeSourceLiveCore_strictMono P.n i.val) (hTime₀ i) (hTime₁ i) (hTime₂ i) (hCap₀ i) (hCap₁ i) (hCap₂ i)
      (hWord i) prev.live prev.core _ prev.support (Nat.lt_irrefl _) (message i false) (message i true) y (hSeed.symm ▸ hValid)
      (fun j => (congrFun hWork j).trans (hBank i j)) (fun j hj => (hSlot j hj).trans (hLocal i j))
      (hReply false _ (hPrepared i false)) (hReply true _ (hPrepared i true))
    let z (r : ScheduledHistoryReport P i.val) := nativeArenaAttemptOutput e r₁ (formatted r.1) r.2.1 r.2.2
    have hPreserve (r : ScheduledHistoryReport P i.val) (u : Fin area) (hu : u ∉ touched i) : z r u = y u :=
      nativeArenaAttemptOutput_preserves e (bank i) r₀ r₁ y (formatted r.1) r (hFrame r.1) u hu
    have hValidNext (r : ScheduledHistoryReport P i.val) : valid (i.val+1) (z r) := by
      refine ⟨fun u h => (hPreserve r u (h i (Nat.lt_succ_self _))).trans (hy.1 u (fun j hj => h j (Nat.lt_succ_of_lt hj))),?_⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        have hRaw : e (outcome P.n .expectedBad) ∉ Set.range r₁ := fun ⟨u,hu⟩ =>
          arenaTail_off_attempt P.n rounds extra i ((A i).secondPorts.report u) ⟨outcome P.n .expectedBad,hu.symm⟩
        exact (nativeArenaAttemptOutput_expectedBad e r₁ (formatted r.1) r.2.1 r.2.2 hRaw).trans
          ((congrFun (hControl r.1).1 2).trans (congrArg (fun v => markedPolicyRecord right
            (readPolicy (original := original) S bits C₀ d κ L modes i v) 2) hSeed))
      · have hj' : j < i := by
          have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
          change j.val < i.val
          omega
        have hProver : outcome P.n .expectedBad ∉ Set.range (proverCore P.n) :=
          fun ⟨u,hu⟩ => (kept P.n).outcomeOff .expectedBad (by decide) ⟨regularTagInputWire P.n u,hu⟩
        exact (hPreserve r _ (scheduledHistoryTouched_off_attempt (time := time) P base M hWidth work i j (fun he => hji he.symm) _ hProver)).trans
          (hy.2 j hj')
    refine ⟨z,hValidNext,?_,?_,?_⟩
    · intro r
      have hR₀ (j : Fin (A i).first.outW.length) : r₀ j ∉ Set.range e := arenaTail_off_attempt P.n rounds extra i ((A i).firstPorts.report j)
      have hR₁ (j : Fin (A i).second.outW.length) : r₁ j ∉ Set.range e := arenaTail_off_attempt P.n rounds extra i ((A i).secondPorts.report j)
      have hRB (j : Fin (A i).first.outW.length) : r₀ j ∉ Set.range (bank i) := fun ⟨v,hv⟩ =>
        scheduledReport_off_formatterBase (time := time) P base M hWidth i false j ⟨work i v,hv⟩
      have hRaw (j : Fin (A i).first.outW.length) : r₀ j ∉ Set.range r₁ := fun ⟨v,hv⟩ =>
        scheduledRawReport_off_placedReply (time := time) P base M hWidth i i false true (by simp) j
          ⟨_,((A i).secondPorts.placement_report rounds v).trans hv⟩
      have heq : read i.val (z r) = nativeArenaAttemptRead e r₀ r₁ (z r) := dif_pos i.isLt
      exact heq.trans (nativeArenaAttemptRead_formatted e (bank i) r₀ r₁ y (formatted r.1) r (hFrame r.1) hRB hR₀ hR₁ hRaw)
    · intro r j hj
      let old : Fin rounds := ⟨j,hj.trans i.isLt⟩
      let first := scheduledPorts (time := time) P base M hWidth old false
      let second := scheduledPorts (time := time) P base M hWidth old true
      let et := attemptPlacement P.n rounds extra old
      have hOffProver (u : Fin (NativeMarkedKeepLayout.width P.n)) (hu : u ∉ Set.range (defect P.n).data) :
          u ∉ Set.range (proverCore P.n) := fun ⟨v,hv⟩ => hu ⟨regularTagInputWire P.n v,hv⟩
      have hEqual (u : Fin (NativeMarkedKeepLayout.width P.n)) (hu : u ∉ Set.range (defect P.n).data) : z r (et u) = y (et u) :=
        hPreserve r _ (scheduledHistoryTouched_off_attempt (time := time) P base M hWidth work i old (ne_of_gt hj) u (hOffProver u hu))
      have hRead (b : Bool) (u : Fin extra) (hu : tail u ∈ Set.range ((scheduledPorts (time := time) P base M hWidth old b).placement rounds)) :
          z r (tail u) = y (tail u) := hPreserve r _
        (scheduledHistoryTouched_off_reply (time := time) P base M hWidth work i old (ne_of_gt hj) b u hu)
      have hReadOf (w : Qubits area) : read j w = nativeArenaAttemptRead et (first.report.trans tail) (second.report.trans tail) w :=
        dif_pos old.isLt
      rw [hReadOf,hReadOf]
      exact Prod.ext (funext fun v => hRead false _ ⟨_,first.placement_report rounds v⟩)
        (Prod.ext (Prod.ext (hEqual _ (kept P.n).historyOffData) (funext fun v => hEqual _ ((reentry P.n).answerOff v)))
          (funext fun v => hRead true _ ⟨_,second.placement_report rounds v⟩))
    · intro φ
      refine (hRun φ).trans ?_
      let F (r : ScheduledHistoryReport P i.val) := Steane.spectatorAmplitude (live (i.val+1) i.isLt) (z r) (next i.val r φ)
      calc
        _ = ∑ u : Qubits (A i).first.outW.length, ∑ p : Bool × Qubits 9, ∑ v : Qubits (A i).second.outW.length, F (u,p,v) := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro p _
          apply Finset.sum_congr rfl
          intro v _
          have hNext := nativeChartResponse_reentry_eq_branch core (nativeSourceLiveCore_strictMono P.n i.val)
            (A i).second (anchor i)
            (readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip (y ∘ place) u)
            (markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i (y ∘ place)) 0)
            p.1 (readContinuation (original := original) S bits C₀ d κ L modes i (y ∘ place)) (message i true) p.2 v
            (nativeChartResponse core (A i).first (message i false) φ u)
          let logical (seed : Qubits (width original rounds K bits)) :=
            nativeMarkedRoundBranch (placeSourceRound core (A i).second) (anchor i)
              (readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip seed u)
              (markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i seed) 0) p.1
              (readContinuation (original := original) S bits C₀ d κ L modes i seed) (message i true) p.2
              (v ∘ Fin.cast (placeSourceRound_report_length core (A i).second))
              (nativeChartResponse core (A i).first (message i false) φ u)
          have hLogical : next i.val (u,p,v) φ = logical (x ∘ place) := dif_pos i.isLt
          have hKet := hNext.trans ((congrArg logical hSeed).trans hLogical.symm)
          let E := nativeArenaChartExtension_attempt core prev.live _ prev.support prev.core i (Nat.lt_irrefl _)
          have hLive : E.ambient = live (i.val+1) i.isLt := nativeArenaPrefixChart_extend P.n rounds extra i
          exact congrArg₂ (fun f ket => Steane.spectatorAmplitude f (z (u,p,v)) ket) hLive hKet
        _ = _ := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl (fun u _ => (Fintype.sum_prod_type (fun r => F (u,r.1,r.2))).symm)
  obtain ⟨log,hFrame,hRead,hRun⟩ := nativeArena_chronologicalHistory A (ScheduledHistoryReport P) (nativeSourceWidth P.n)
    live read next valid x (zeroState P.n) hInitial hStep
  exact ⟨log,fun t ht p => (hFrame t ht p).1,fun t ht p => (hFrame t ht p).2,hRead,
    fun t ht => (congrArg (runLayered (prefixCircuit A [] t)) hStart.symm).trans (hRun t ht)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
