import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceFactors

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 10200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Letters (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)

/-- The prover at the original physical Bell and graph clocks uses
the conjugated strategy on the conjugated majority sector. -/
abbrev nativeRecordedGraphProver (P : Prover) (majority : Bool) : Prover :=
  ⟨P.n,if majority then P.conjugated.steps else P.steps⟩

/-- The exact dependent original Bell, edge and terminal replies
of a recorded graph observer. -/
abbrev NativeRecordedGraphObserver (P : Prover) (N : ℕ) (majority : Bool) (plans : List MBQCCopyPlan) (A O : Type*) :=
  let prover := nativeRecordedGraphProver P majority
  let stop := 2*N
  Outcome prover.steps[stop]? → Path prover (stop+1) (mbqcPlanEdgeRounds plans) →
    Path prover (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
      (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)

/-- Only the literal clock and majority indices change when the
canonical observer is moved to the shared packed source chart. -/
def nativeRecordedGraphObserverEquiv (P : Prover) (plans : List MBQCCopyPlan) (A O : Type*)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority') :
    NativeRecordedGraphObserver P N majority plans A O ≃ NativeRecordedGraphObserver P N' majority' plans A O :=
  Equiv.cast (congrArg₂ (fun n b => NativeRecordedGraphObserver P n b plans A O) hN hMajority)

/-- Moving the actual observer to the common clock preserves its
original selected rows, accepted replies and entire source witness
tape. -/
theorem protocolNativeGraphOriginalRecordedObserverSupported_transport {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (witness : Seed plans → Str × Transcript) (log : RSPAttemptLog) (selected : A ↪ Rows plans)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V (nativeRecordedGraphProver P majority)
      lam C (2*N) r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V (nativeRecordedGraphProver P majority')
      lam C (2*N') r decode plans columns witness log selected
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- The original literal recorded graph output reads the same
physical observer after exact clock and majority transport. -/
theorem protocolNativeGraphOriginalRecordedOutput_transport {A O R B I J : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype J] {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (cap r : ℕ) [NeZero r] (plans : List MBQCCopyPlan) (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs plans) (comp₁ : Fin z₁ ↪ Inputs plans)
    (equator₂ : Fin e₂ ↪ Inputs plans) (comp₂ : Fin z₂ ↪ Inputs plans)
    (K : Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (selected : A ↪ Rows plans) (allowL : Letters e₁ z₁ → Prop) (allowR : Letters e₂ z₂ → Prop)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority) x (2*N) cap r plans columns
      log E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    protocolNativeGraphOriginalRecordedOutput front (nativeRecordedGraphProver P majority') x (2*N') cap r plans columns
      log E ψ φ spectator aux equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- The original authenticated source witness keeps its exact tape
and transcript when the attempt count is read on the shared chart.
Its source span and seed read use the same transported boundary. -/
theorem nativeRecordedGraphSourceWitness_transport {S : QFHEScheme}
    (p : RSPPublicSetup) [NeZero p.side] (lam : ℕ) (C : TargetCircuit) (cap boundary : ℕ) (after : Str)
    (plans : List MBQCCopyPlan) {N N' : ℕ} (hN : N = N')
    (log : Seed plans → RSPAttemptLog) (witness : Seed plans → Str × Transcript) (priorLog : RSPAttemptLog) :
    let witnessAt (count : ℕ) :=
      let bits := count*rspAttemptCoinWidth S p.security p.depth p.bits
      ∀ seed : Seed plans, ProtocolSourceLogRealized S p cap ((witness seed).1.drop bits) (log seed) (witness seed) ∧
        (witness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (witness seed).1 = plans ∧
        originalRSPGraphSeed plans (log seed) (witness seed).1 bits = seed ∧
        p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage p.side (log seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log seed) raw = rspTagReplyAccepted p.side priorLog raw
    witnessAt N ↔ witnessAt N' := by
  cases hN
  rfl

/-- Reindex the original raw source Kraus record inside the same
literal graph observer, keeping all other original sums fixed. -/
theorem protocolNativeGraphOriginalRecordedOutput_reindexRaw {A O R B I I' J : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype I'] [Fintype J] {e₁ z₁ e₂ z₂ : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    (plans : List MBQCCopyPlan) (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (log : RSPAttemptLog) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ)
    (spectator : Matrix R J ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ Inputs plans) (comp₁ : Fin z₁ ↪ Inputs plans)
    (equator₂ : Fin e₂ ↪ Inputs plans) (comp₂ : Fin z₂ ↪ Inputs plans)
    (K : Letters e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (L : Letters e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (selected : A ↪ Rows plans) (allowL : Letters e₁ z₁ → Prop) (allowR : Letters e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) (index : I' ≃ I) :
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans columns log E ψ φ spectator aux
      equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe =
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r plans columns log E ψ φ spectator aux
      equator₁ comp₁ equator₂ comp₂ (fun d i => K d (index i)) (fun d i => L d (index i)) selected allowL allowR observe := by
  unfold protocolNativeGraphOriginalRecordedOutput
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : rspTagReplyAccepted r log ((reply P.steps[stop]? a).take cap) = true
  · simp only [if_pos h]
    rw [← index.sum_comp]
  · simp only [if_neg h]

/-- The outer mean over original unused replies keeps its full
denominator under the exact original finite reindexing. -/
theorem nativeRecordedGraphUnusedMean_reindex {U U' Y : Type*} [Fintype U] [Fintype U']
    [AddCommMonoid Y] [Module ℂ Y] (index : U' ≃ U) (read : U → Y) :
    (Fintype.card U : ℂ)⁻¹ • ∑ u : U, read u =
      (Fintype.card U' : ℂ)⁻¹ • ∑ u : U', read (index u) := by
  rw [Fintype.card_congr index,index.sum_comp]

/-- The shared raw cell and the original mode book index exactly the
same unused replies at their original chronological positions. -/
def nativeSourcePristineGraphRawCell_originalBook_unusedEquiv {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    cell.OriginalGraphUnused ≃ actual.OriginalGraphUnused := by
  intro actual
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Reindexing the unused reply and shared spectator coordinates
preserves the exact original coherent spectator column. -/
theorem nativeSourcePristineGraphRawCell_originalBook_spectator_apply {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority : Bool) (u : cell.OriginalGraphUnused) :
    let Ref (k : ℕ) := Qubits (p.side*p.side-k) × (Qubits P.n × (RSPTagVertex p.side × Fin 8 → Bool))
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let index := nativeSourcePristineGraphRawCell_originalBook_unusedEquiv P p hN hm hK hSize modes hModes cipher reference T f cell
    let carry := Equiv.cast (congrArg Ref hm)
    ∀ v : Ref m, actual.originalGraphSpectator modes rfl majority (index u) (carry v) =
      cell.originalGraphSpectator modes hModes majority u v := by
  intro Ref actual index carry v
  subst N'
  subst m'
  cases hModes
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
