import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellRecordedMean
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open RSPMBQCSharedReplay Distillation MBQCPadWord
open scoped Classical Matrix

attribute [local irreducible] commonInput protocolNativeTargetCutOutput NativeFixedTranscript.Path
  originalGraphSeedHistory mbqcOriginalRosterSeedTerminalPads validateCopies

private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev SelectedRead (A : Type*) (P : Prover) (O : Type*) :=
  (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ)

/-- Every nonzero selected-pad reader is the literal cut of a source
witness with that pad table and an accepted original graph record. -/
def protocolNativeGraphOriginalRecordedObserverSupported {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : Seed plans → Str × Transcript) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → SelectedRead A P O) : Prop :=
  let x := commonInput lam C
  let msg := (rspVerifierTagMessage r priorLog).take (V.msgBound x)
  let start := stop+1
  ∀ a edge terminal table,
    observe a edge terminal table = 0 ∨ ∃ s : Seed plans,
      let history := (w s).2++[(msg,reply P.steps[stop]? a)]++
        originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
      (front.output (front.view x (w s).1 history)).isSome = true ∧
      mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected = table ∧
      observe a edge terminal table =
        protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) history decode

/-- Every genuine accepted seed of a passing original raw row is
represented at its exact selected pad, with the original continuation. -/
def protocolNativeGraphOriginalRecordedObserverRepresents {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : Seed plans → Str × Transcript) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → SelectedRead A P O) : Prop :=
  let x := commonInput lam C
  let cap := V.msgBound x
  let msg := (rspVerifierTagMessage r priorLog).take cap
  let start := stop+1
  ∀ a edge terminal, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true →
    ∀ s : Seed plans,
      let tail := originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
      let history := (w s).2++[(msg,reply P.steps[stop]? a)]++tail
      validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x tail = true →
        observe a edge terminal (mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected) =
          protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) history decode

/-- The same tape witness makes each recorded reader a positive,
trace-bounded observer for both arms of the graph output. -/
theorem protocolNativeGraphOriginalRecordedObserverSupported.toSelectedGraphObserver {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit}
    {stop r : ℕ} [NeZero r] {decode : Str → Option O} {plans : List MBQCCopyPlan}
    {hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns}
    {w : Seed plans → Str × Transcript} {priorLog : RSPAttemptLog}
    {selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows)}
    {observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum → SelectedRead A P O}
    (h : protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop r decode
      plans hCols w priorLog selected observe) (a) (edge) (terminal) :
    ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe a edge terminal) := by
  intro table
  rcases h a edge terminal table with hz | ⟨seed,_,_,hRead⟩
  · exact Or.inl hz
  · exact Or.inr ⟨(w seed).1,_,hRead⟩

/-- A single authenticated family of selected-pad readers suffices for
all guarded physical Pauli coefficients and all spectator columns. -/
theorem protocolNativeGraphSourcePauliSeedReadout_originalRecords {A O Ref : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows))
    (hSeed : ∀ s, originalRSPGraphSeed plans (log s) (w s).1 bits = s)
    (hMessage : ∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog)
    (hBell : ∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds plans
    let Row := Path P start e
    let End := Path P (start+e) (mbqcOriginalTerminalSizes plans).sum
    let passed (a : Outcome bell) := rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
    let tail (edge : Row) (terminal : End) (s : Seed plans) :=
      originalGraphSeedHistory P plans front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)
    let history (a : Outcome bell) (edge : Row) (terminal : End) (s : Seed plans) :=
      (w s).2++[(msg,reply bell a)]++tail edge terminal s
    let pad (edge : Row) (s : Seed plans) : A → ZMod 2 × ZMod 2 :=
      mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected
    let read (a : Outcome bell) (edge : Row) (terminal : End) (s : Seed plans) :=
      protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x) (history a edge terminal s) decode
    let supported (a : Outcome bell) (edge : Row) (terminal : End) (obs : SelectedRead A P O) :=
      ∀ table, obs table = 0 ∨ ∃ s : Seed plans,
        (front.output (front.view x (w s).1 (history a edge terminal s))).isSome = true ∧
          pad edge s = table ∧ obs table = read a edge terminal s
    let represents (a : Outcome bell) (edge : Row) (terminal : End) (obs : SelectedRead A P O) :=
      ∀ s : Seed plans, validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x (tail edge terminal s) = true →
        obs (pad edge s) = read a edge terminal s
    (∀ a edge terminal, passed a → ∃ obs, supported a edge terminal obs ∧ represents a edge terminal obs) →
    ∃ observe : Outcome bell → Row → End → SelectedRead A P O,
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop r decode
        plans hCols w priorLog selected observe ∧
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop r decode
        plans hCols w priorLog selected observe ∧
      ∀ {B I : Type*} [Fintype I] {e₁ z₁ e₂ z₂ : ℕ}
        (E : MBQCOriginalRosterBasis plans Ref 0 ≃ B × Ref) (ψ : B → ℂ) (η : Ref → ℂ)
        (equator₁ : Fin e₁ ↪ Inputs plans) (comp₁ : Fin z₁ ↪ Inputs plans)
        (equator₂ : Fin e₂ ↪ Inputs plans) (comp₂ : Fin z₂ ↪ Inputs plans)
        (K : Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
        (L : Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
        (allow : Seed plans → Prop) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop),
        let book (s : Seed plans) := (mbqcOriginalRosterInputKeysEquiv plans).symm s.1
        let descriptionsL (s : Seed plans) := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
        let descriptionsR (s : Seed plans) := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
        (∀ s, allowL (descriptionsL s) ↔ allow s) → (∀ s, allowR (descriptionsR s) ↔ allow s) →
        (Fintype.card (Seed plans) : ℂ)⁻¹ • (∑ s : Seed plans, if allow s then
          fun o => protocolNativeGraphSourcePauliSeedReadout front prior V P lam C stop bits r decode o plans
            (w s) (log s) E ψ η (K (descriptionsL s)) (L (descriptionsR s)) else 0) =
        protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans hCols priorLog E ψ ψ
          (Matrix.replicateCol Unit η) (1 : Matrix Ref Ref ℂ) equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe := by
  intro x cap bell msg start e Row End passed tail history pad read supported represents hRaw
  let observe (a : Outcome bell) (edge : Row) (terminal : End) : SelectedRead A P O :=
    if h : passed a then (hRaw a edge terminal h).choose else 0
  have hSupported (a : Outcome bell) (edge : Row) (terminal : End) : supported a edge terminal (observe a edge terminal) := by
    by_cases h : passed a
    · unfold observe
      rw [dif_pos h]
      exact (hRaw a edge terminal h).choose_spec.1
    · unfold observe
      rw [dif_neg h]
      intro table
      left
      rfl
  have hRepresents (a : Outcome bell) (edge : Row) (terminal : End) (h : passed a) :
      represents a edge terminal (observe a edge terminal) := by
    unfold observe
    rw [dif_pos h]
    exact (hRaw a edge terminal h).choose_spec.2
  refine ⟨observe,hSupported,hRepresents,?_⟩
  intro B I hI e₁ z₁ e₂ z₂ E ψ η equator₁ comp₁ equator₂ comp₂ K L allow allowL allowR book descriptionsL descriptionsR hL hR
  unfold protocolNativeGraphSourcePauliSeedReadout
  exact protocolNativeGraphSourceBellReadout_recordedMean front prior V P lam C stop bits r decode plans hCols
    w log priorLog E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix Ref Ref ℂ) equator₁ comp₁ equator₂ comp₂ K L selected
    allow allowL allowR observe hSeed hMessage hBell hL hR hRepresents

end QSampVerif.HNTest.NativeMeasurement
