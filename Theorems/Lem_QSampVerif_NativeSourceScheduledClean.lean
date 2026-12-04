import Theorems.Lem_QSampVerif_NativeSourceScheduledFormat
import Theorems.Lem_QSampVerif_NativeMarkedKeepCompilerFiber
import Theorems.Lem_QSampVerif_RSPNativeMarkedScheduledSlot

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedReplyPorts MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original-message prepass keeps every coordinate blank outside
the initial sampler and the scheduled message workspaces. -/
theorem scheduledCircuit_blank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
    ∀ j : Fin area, j ∉ Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) →
      j ∉ Set.range layout.workspace → ∀ x, x j = true →
      runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L
        modes M hWidth) (zeroState area) x = 0 := by
  intro K base reserved area layout j hInit hWorkspace
  let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  let loader := programListCircuit M cap time layout words
  have hRun : runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth) (zeroState area) = runLayered loader (runLayered init (zeroState area)) :=
    List.foldl_append ..
  rw [hRun]
  apply runLayered_blank_targets loader j
  · intro l hl g hg hMix
    exact hWorkspace (programListCircuit_target_mem M cap time layout words hl hg hMix)
  · intro x hOne
    by_contra hNonzero
    exact Bool.false_ne_true ((placedCircuit_blank P.n original rounds K bits diagnosis continuation policy reserved
      d x j hNonzero hInit).symm.trans hOne)

/-- The workspace of a scheduled format is still zero after the
first prover reply at its designated attempt. -/
theorem scheduledFirstReply_formatBlank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let bank := formatPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i (bank i)) (anchor : Fin rounds → Fin 9)
      (future : Fin rounds) (j : Fin (formatWidth diagnosis continuation policy)),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchor i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, x (bank future j) = true →
      runLayered ((A future).firstPorts.circuit rounds) (prefixState A prepass future.val) x = 0 := by
  intro K base reserved area bank formats anchor future j A prepass
  let work := formatInBase original rounds K bits diagnosis continuation policy
  let baseWire := markedFormatterBaseWire P.n rounds base reserved
  let wire := bank future j
  let inspect (x : Qubits area) := x wire
  have hPrefix (t : ℕ) (ht : t ≤ future.val) : ∀ x, prefixState A prepass t x ≠ 0 → inspect x = false := by
    induction t with
    | zero =>
      intro x hx
      by_contra h
      have hInit : wire ∉ Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) := by
        rintro ⟨k,hk⟩
        exact initialPlace_off_formatPlace P.n original rounds K bits diagnosis continuation policy reserved future k ⟨j,hk.symm⟩
      let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
      have hWorkspace : wire ∉ Set.range layout.workspace := by
        rintro ⟨k,hk⟩
        exact layout.disjoint (work future j) k hk.symm
      exact hx (scheduledCircuit_blank P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
        wire hInit hWorkspace x (Bool.eq_true_of_not_eq_false h))
    | succ t ih =>
      have ht' : t < future.val := ht
      let i : Fin rounds := ⟨t,ht'.trans future.isLt⟩
      have hOff : work future j ∉ Set.range (work i) := by
        intro hi
        exact Set.disjoint_left.mp (formatInBase_disjoint original rounds K bits diagnosis continuation policy
          future i (fun h => ht'.ne (congrArg Fin.val h).symm)) ⟨j,rfl⟩ hi
      have hComm (b : Bool) : markedHistoryFiber inspect b (runLayered ((A i).circuit i) (prefixState A prepass t)) =
          runLayered ((A i).circuit i) (markedHistoryFiber inspect b (prefixState A prepass t)) :=
        scheduledMarkedAttempt_baseFiber (time := time) P base M hWidth i (work i) (fun (_ : Unit) => work future j)
          (fun _ => hOff) (fun z => z ()) b (formats i) (anchor i) _
      rw [prefixState_succ A prepass t i.isLt]
      exact historySupport_of_commutes _ inspect (fun b => b = false) _ hComm (ih ht'.le)
  have hReply : wire ∉ Set.range ((A future).firstPorts.placement rounds) :=
    scheduledPorts_off_formatterBase (time := time) P base M hWidth future false (work future j)
  intro x hx
  change runLayered (Steane.embedCircuit ((A future).firstPorts.placement rounds) _) (prefixState A prepass future.val) x = 0
  rw [Steane.runEmbedded_apply]
  have hZero : (fun y => prefixState A prepass future.val (Steane.replaceBits ((A future).firstPorts.placement rounds) x y)) =
      fun _ => 0 := by
    funext y
    by_contra h
    have hFalse := hPrefix future.val le_rfl _ h
    change Steane.replaceBits ((A future).firstPorts.placement rounds) x y wire = false at hFalse
    rw [Steane.replaceBits_outside _ _ _ _ hReply,hx] at hFalse
    cases hFalse
  rw [hZero,Steane.runLayered_zero]

/-- The original first reply leaves the current auxiliary chart blank
on every basis branch of the literal scheduled prefix. -/
theorem scheduledFirstReply_auxBlank {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (future : Fin rounds) (w : Fin (NativeMarkedKeepLayout.width P.n)), w ∉ Set.range (proverCore P.n) →
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchor i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, x (attemptPlacement P.n rounds extra future w) = true →
      runLayered ((A future).firstPorts.circuit rounds) (prefixState A prepass future.val) x = 0 := by
  intro K base reserved extra area baseWire work formats anchor future w hw A prepass
  let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  have hInit (x : Qubits area) (hx : x (attemptPlacement P.n rounds extra future w) = true) :
      runLayered init (zeroState area) x = 0 := by
    by_contra h
    have hOff : attemptPlacement P.n rounds extra future w ∉
        Set.range (initialPlace P.n original rounds K bits diagnosis continuation policy reserved) := by
      rintro ⟨j,hj⟩
      exact arenaTail_off_attempt P.n rounds extra future (coreWire base reserved (initialInBase original rounds K bits
        diagnosis continuation policy j)) ⟨w,hj.symm⟩
    exact Bool.false_ne_true ((placedCircuit_blank P.n original rounds K bits diagnosis continuation policy reserved
      d x _ h hOff).symm.trans hx)
  have hBanks (i : Fin rounds) : Set.range ((work i).trans baseWire) ⊆ Set.range baseWire := by
    rintro u ⟨j,rfl⟩
    exact ⟨work i j,rfl⟩
  exact scheduledMarkedAttempt_firstReply_blank_aux (time := time) P base M hWidth words future w hw
    (fun i => (formats i).inBank (hBanks i)) anchor init hInit

/-- The actual first reply and all three installed programs leave every
unused current auxiliary coordinate initialized before extraction. -/
theorem scheduledFormatted_beforeKeep_blank {original rounds cap time : ℕ} {f f₀ f₁ f₂ : Str → Str}
    (P : Prover) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hWidth : P.size ≤ 2*cap)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (B : TM2ComputableInPolyTime (id : Str → Str) id f₂) [∀ j, Fintype (B.tm.Γ j)]
    (cap₀ t₀ cap₁ t₁ cap₂ t₂ : ℕ) (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁) (hFit₂ : 3 ≤ cap₂)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (i : Fin rounds)
    (anchor : Fin rounds → Fin 9) :
    let K := modes.length
    let w₀ := Padded.width D.toTM2ComputableAux cap₀ t₀
    let w₁ := Padded.width C.toTM2ComputableAux cap₁ t₁
    let w₂ := Padded.width B.toTM2ComputableAux cap₂ t₂
    let base := baseWidth original rounds K bits w₀ w₁ w₂
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let e := attemptPlacement P.n rounds extra i
    let A := fun j => scheduledFormattedAttempt (original := original) (time := time) P M hWidth D C B cap₀ t₀ cap₁ t₁ cap₂ t₂
      hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits w₀ w₁ w₂ C₀ d κ L modes M hWidth
    let formatted := runLayered (A i).formatRecord (runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val))
    ∀ x : Qubits area, formatted x ≠ 0 → ∀ w, w ∉ Set.range (proverCore P.n) → w ∉ formatRecordWires P.n → x (e w) = false := by
  intro K w₀ w₁ w₂ base reserved extra area e A prepass formatted x hx w hCore hOff
  let formats := fun j : Fin rounds => scheduledReplyFormat (original := original) (time := time) P M hWidth D C B
    cap₀ t₀ cap₁ t₁ cap₂ t₂ hFit₀ hFit₁ hFit₂ bits C₀ d κ L modes j code clip
  let raw := (A i).firstPorts.report.trans (arenaTail P.n rounds extra)
  let input := runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val)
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
  exact hx (runLayered_blank_targets (formats i).circuit (e w) hTargets input hInitial x (Bool.eq_true_of_not_eq_false ht))

/-- Immediately before extraction the current chart contains exactly
the incoming live prover fiber, with all non-input chart bits zero. -/
theorem scheduledBeforeExtraction_input {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (i : Fin rounds),
    let chart := (defect P.n).data.trans (attemptPlacement P.n rounds extra i)
    (∀ j l, l ∈ (formats i).circuit → ∀ g ∈ l, historyMixingWire g ≠ some (chart j)) →
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let ψ := runLayered (formats i).circuit (runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val))
    ∀ x : Qubits area,
    let φ : QState P.n := fun v => ψ (Steane.replaceBits chart x
      (Steane.replaceBits (regularTagInputWire P.n) (fun _ => false) v))
    ∀ z, ψ (Steane.replaceBits chart x z) = Steane.onRegister (regularTagInputWire P.n) φ z := by
  intro K base reserved extra area baseWire work formats anchor i chart hChart A prepass ψ x φ
  have hBlank (j : Fin (regularTagWidth P.n)) (hj : j ∉ Set.range (regularTagInputWire P.n)) :
      ∀ x, x (chart j) = true → ψ x = 0 := by
    apply runLayered_blank_targets (formats i).circuit (chart j) (hChart j)
    apply scheduledFirstReply_auxBlank P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth formats anchor i ((defect P.n).data j)
    rintro ⟨k,hk⟩
    exact hj ⟨k,(defect P.n).data.injective hk⟩
  exact markedKeepInput_of_chartBlank chart ψ hBlank x

/-- The coherent scheduled prefix preserves any condition on the
initialized source tape, including at the end of the attempt clock. -/
theorem scheduledPrefix_initial_support {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (t : ℕ) (valid : Qubits (MarkedSourcePrepass.width original rounds K bits) → Prop),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (x ∘ place)) →
    ∀ x, prefixState A prepass t x ≠ 0 → valid (x ∘ place) := by
  intro K base reserved area baseWire work place formats anchor t valid A prepass hInitial
  classical
  let seed := initialInBase original rounds K bits diagnosis continuation policy
  let word := prefixCircuit A [] t
  let φ := runLayered prepass (zeroState area)
  have hState : prefixState A prepass t = runLayered word φ := by
    rw [← prefixCircuit_run A prepass t,prefixCircuit_run_from]
    exact (prefixCircuit_run_from A [] t φ).symm
  have hComm (b : Qubits (MarkedSourcePrepass.width original rounds K bits)) :
      markedHistoryFiber (fun x => x ∘ place) b (runLayered word φ) =
        runLayered word (markedHistoryFiber (fun x => x ∘ place) b φ) :=
    scheduledPrefix_baseFiber (time := time) P base M hWidth work seed
      (fun i j => initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i j)
      id b t formats anchor φ
  rw [hState]
  exact historySupport_of_commutes word (fun x => x ∘ place) valid φ hComm hInitial

/-- The first ciphertext reply and all earlier calls preserve validity
of the actual initialized source tape on occupied branches. -/
theorem scheduledFirstReply_initial_support {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9)
      (i : Fin rounds) (valid : Qubits (MarkedSourcePrepass.width original rounds K bits) → Prop),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    (∀ x, runLayered prepass (zeroState area) x ≠ 0 → valid (x ∘ place)) →
    ∀ x, runLayered ((A i).firstPorts.circuit rounds) (prefixState A prepass i.val) x ≠ 0 → valid (x ∘ place) := by
  intro K base reserved area baseWire work place formats anchor i valid A prepass hInitial
  let seed := initialInBase original rounds K bits diagnosis continuation policy
  have hPrefix (x : Qubits area) (hx : prefixState A prepass i.val x ≠ 0) : valid (x ∘ place) :=
    scheduledPrefix_initial_support P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
      formats anchor i.val valid hInitial x hx
  let ports := (A i).firstPorts
  let e := ports.placement rounds
  have hOff (j : Fin (MarkedSourcePrepass.width original rounds K bits)) : place j ∉ Set.range e :=
    scheduledPorts_off_formatterBase (time := time) P base M hWidth i false (seed j)
  intro x hx
  by_contra h
  change runLayered (Steane.embedCircuit e _) (prefixState A prepass i.val) x ≠ 0 at hx
  rw [Steane.runEmbedded_apply] at hx
  have hZero : (fun y => prefixState A prepass i.val (Steane.replaceBits e x y)) = fun _ => 0 := by
    funext y
    by_contra hy
    have hSame : Steane.replaceBits e x y ∘ place = x ∘ place :=
      funext fun j => Steane.replaceBits_outside _ _ _ _ (hOff j)
    exact h (hSame ▸ hPrefix _ hy)
  rw [hZero,Steane.runLayered_zero] at hx
  exact hx rfl

/-- The physical mark bank and the zero abort input remain correct
through each occupied prefix, including the terminal prefix. -/
theorem scheduledPrefix_counterInputs {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let work := formatInBase original rounds K bits diagnosis continuation policy
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire)) (anchor : Fin rounds → Fin 9) (t : ℕ),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j).circuit (anchor j)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ x : Qubits area, prefixState A prepass t x ≠ 0 →
    let v := x ∘ place
    let tape := (tapeLayout original rounds K bits).read v
    (∀ j, v (marks original rounds K bits j) = tape.marks j) ∧ v (zeroWire original rounds K bits) = false := by
  intro K base reserved area baseWire work place formats anchor t A prepass
  let valid (v : Qubits (MarkedSourcePrepass.width original rounds K bits)) : Prop :=
    (∀ j, v (marks original rounds K bits j) = ((tapeLayout original rounds K bits).read v).marks j) ∧
      v (zeroWire original rounds K bits) = false
  apply scheduledPrefix_initial_support P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth formats anchor t valid
  intro y hy
  have hMark := (scheduledCircuit_records P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    hd hTime hCap y hy).1
  obtain ⟨x,hx,hSame⟩ := scheduledCircuit_occupied P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    hTime hCap y hy
  exact ⟨hMark,(congrFun hSame _).trans (placedCircuit_zeroWire P.n original rounds K bits diagnosis continuation policy reserved d hd x hx)⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
