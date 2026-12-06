import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellSeedAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier

set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord RSPMBQCSharedReplay Distillation CCZInjection
open scoped Classical Matrix

private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The original accepted Bell and graph records in their shared
Fourier and selected terminal pad coordinates. -/
noncomputable def protocolNativeGraphOriginalRecordedOutput {A O R B I T : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front : ClassicalVerifier) (P : Prover) (x : Str)
    (stop cap r : ℕ) [NeZero r] (p : List MBQCCopyPlan) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (priorLog : RSPAttemptLog) (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ)
    (U : Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs p) (comp₁ : Fin z₁ ↪ Inputs p)
    (equator₂ : Fin e₂ ↪ Inputs p) (comp₂ : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ Rows p) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds p) →
      Path P (stop+1+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum →
      (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let clearL (j : T) (u : MBQCOriginalRosterBasis p R 0) := ψ (E u).1 * U (E u).2 j
    let clearR (j : T) (u : MBQCOriginalRosterBasis p R 0) := φ (E u).1 * U (E u).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let Path₁ := Path P start e
    let Path₂ := Path P (start+e) t
    let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
    let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
    let G (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL j)
    let H (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR j)
    ∑ a : Outcome bell, if rspTagReplyAccepted r priorLog ((reply bell a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : Labels e₁ z₁, ∑ ω : Labels e₂ z₂,
        (Fintype.card Public : ℂ)⁻¹ • ∑ angles : Public,
          ∑ q : FutureUseMasks width 0 e, ∑ f : Frames, ∑ g : Frames,
            (Fintype.card (Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows p → ZMod 4,
              let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
                edge terminal angles τ (fun _ => false) q
              record.selectedPairedOutput hCols (G a i j ν) (H a i j ω) f g selected aux (observe a edge terminal)
      else 0

/-- The authenticated Bell readout keeps the same positive observer
at every raw Bell, graph and terminal record. Its guarded long-key
mean is the literal paired Fourier expansion over these records. -/
theorem protocolNativeGraphSourceBellReadout_recordedMean {A O R B I T : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (p : List MBQCCopyPlan)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (w : Seed p → Str × Transcript) (log : Seed p → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs p) (comp₁ : Fin z₁ ↪ Inputs p)
    (equator₂ : Fin e₂ ↪ Inputs p) (comp₂ : Fin z₂ ↪ Inputs p)
    (K : Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ Rows p) (allow : Seed p → Prop) (allowL : Labels e₁ z₁ → Prop) (allowR : Labels e₂ z₂ → Prop) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let m := mbqcPlanVertices p
    let book (s : Seed p) := (mbqcOriginalRosterInputKeysEquiv p).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
    let originalNext (s : Seed p) := retainedNext p (rspMBQCKeyList (log s) m (mbqcKeyTape (w s).1 bits m))
      (mbqcMaskTape (w s).1 bits m) front x
    let clearL (j : T) (u : MBQCOriginalRosterBasis p R 0) := ψ (E u).1 * U (E u).2 j
    let clearR (j : T) (u : MBQCOriginalRosterBasis p R 0) := φ (E u).1 * U (E u).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let Path₁ := Path P start e
    let Path₂ := Path P (start+e) t
    let read (a : Outcome bell) (edge : Path₁) (terminal : Path₂) (s : Seed p) :=
      protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
        ((w s).2++[(msg,reply bell a)]++originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) decode
    ∀ (observe : Outcome bell → Path₁ → Path₂ → (A → ZMod 2 × ZMod 2) → Density P →ₗ[ℂ] (O → ℂ)),
    (∀ s, originalRSPGraphSeed p (log s) (w s).1 bits = s) →
    (∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog) →
    (∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) →
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    (∀ a edge terminal, rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true → ∀ s,
      validateCopies p 0 (List.ofFn s.1) (List.ofFn s.2) front x
        (originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) = true →
      observe a edge terminal (mbqcOriginalRosterSeedTerminalPads P p R front x start hCols edge s ∘ selected) =
        read a edge terminal s) →
    (Fintype.card (Seed p) : ℂ)⁻¹ • (∑ s : Seed p, if allow s then
      fun o => protocolNativeGraphSourceBellReadout front prior V P lam C (w s).1 stop r (w s).2 (log s) decode o p
        (originalNext s) (originalRSPGraphSeed p (log s) (w s).1 bits) E ψ φ U aux (K (labelL s)) (L (labelR s)) else 0) =
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r p hCols priorLog E ψ φ U aux
      equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe := by
  intro x cap bell msg start e t m book labelL labelR originalNext clearL clearR mode step D width Public Frames Path₁ Path₂ read
    observe hSeed hMessage hAccepted hAllowL hAllowR hRead
  let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
  let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
  let G (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL j)
  let H (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR j)
  change _ =
    ∑ a : Outcome bell, if rspTagReplyAccepted r priorLog ((reply bell a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : Labels e₁ z₁, ∑ ω : Labels e₂ z₂,
        (Fintype.card Public : ℂ)⁻¹ • ∑ angles : Public,
          ∑ q : FutureUseMasks width 0 e, ∑ f : Frames, ∑ g : Frames,
            (Fintype.card (Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : Rows p → ZMod 4,
              let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
                edge terminal angles τ (fun _ => false) q
              record.selectedPairedOutput hCols (G a i j ν) (H a i j ω) f g selected aux (observe a edge terminal)
      else 0
  funext o
  have hBell := protocolNativeGraphSourceBellReadout_seedAverage front prior V P lam C stop bits r decode o p
    w log priorLog E ψ φ U aux (fun s => K (labelL s)) (fun s => L (labelR s)) allow hSeed hMessage hAccepted
  simp only [Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply,smul_eq_mul]
  refine hBell.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hClass : rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take (V.msgBound (commonInput lam C))) =
      rspTagReplyAccepted r priorLog ((reply bell a).take cap) := rfl
  rw [hClass]
  by_cases ha : rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
  · simp only [if_pos ha]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun terminal _ => ?_
    have hPath := originalGraphSeedFourier_guarded_onRecords (A := A) (O := O) P p R front x start hCols edge terminal aux
      (responseKraus bell msg a) equator₁ comp₁ equator₂ comp₂ (fun ν => K ν i) (fun ν => L ν i)
      (clearL j) (clearR j) selected (read a edge terminal) (observe a edge terminal) allow allowL allowR
      hAllowL hAllowR (hRead a edge terminal ha)
    simpa only [Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply,smul_eq_mul,read,originalGraphSeedHistory,
      G,H,left,right,clearL,clearR,labelL,labelR,book,D,width,Public,Frames,mode,step,cap,bell,msg,start,e,t,m,x] using congrFun hPath o
  · simp only [if_neg ha]

end QSampVerif.HNTest.NativeMeasurement
