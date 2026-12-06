import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedBinaryPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedKraus
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedObserverFactor
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedAfterBell
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphLeafPadQuotient

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup NativeFixedTranscript.Path

private abbrev LeafRows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

private abbrev Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Join the complete original graph and terminal raw paths on their
literal adaptive history, keeping the private key and mask lists. -/
def originalGraphSeedHistory (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (keys : List Key) (mask : Str) : Transcript :=
  adaptiveResourceHistory P (retainedNext plans keys mask V x) start
    (mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum)
    (appendPath P start (mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum a b) []

/-- An observer identified on the passing raw path acts on the exact
signed graph density on every raw path. -/
theorem originalGraphSeedDensity_observe {O R : Type*} [Fintype R] [DecidableEq R]
    (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix R R ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans R 0)
    (seed : (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool))
    (observe read : Den P.n →ₗ[ℂ] (O → ℂ)) :
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let tail := originalGraphSeedHistory P plans V x start a b keys mask
    let ρ := mbqcOriginalRosterSeedCoherentDensity P plans R V x start a b aux u v seed
    (validateCopies plans 0 keys mask V x tail = true → observe = read) → read ρ = observe ρ := by
  intro keys mask tail ρ hObserve
  by_cases hGuard : validateCopies plans 0 keys mask V x tail = true
  · rw [hObserve hGuard]
  · have hd := mbqcOriginalRosterSeedCoherentDensity_kraus P plans R V x start a b aux u v seed
    dsimp only at hd
    change ρ = (if validateCopies plans 0 keys mask V x tail = true then _ else 0) at hd
    rw [if_neg hGuard] at hd
    rw [hd,map_zero,map_zero]

/-- The original guarded physical observer is a function of precisely
the selected binary leaf pads on each fixed original raw graph path.
Every source witness retains its actual tape and complete original
transcript, and the same continuation acts on arbitrary signed graph
densities from the two native source sides. -/
theorem protocolNativeTargetCutOutput_graphSeedObserver
    {S : QFHEScheme} {front prior V : ClassicalVerifier} (hCap : V.msgBound = front.msgBound)
    {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side]
    (w : I → Str × Transcript) (later : I → Str) (log : I → RSPAttemptLog) (bell : I → Str × Str)
    (decode : Str → Option O) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    {base ambient gates reports : ℕ} {recorded : List Str} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let π : Equiv.Perm (Fin (3*7^v)) := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let reveals := protocolPreparationRevealRows lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start : ℕ := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let seed (i : I) := originalRSPGraphSeed plans (log i) (w i).1 bits
    let before (i : I) := (w i).2++[bell i]
    let keys (i : I) := rspMBQCKeyList (log i) m (mbqcKeyTape (w i).1 bits m)
    let mask (i : I) := mbqcMaskTape (w i).1 bits m
    let copies := mbqcVerifierCopies 0 0 start plans
    ∀ (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Path P start (mbqcPlanEdgeRounds plans))
      (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum),
    let tail (i : I) : Transcript := originalGraphSeedHistory P plans front x start a b (keys i) (mask i)
    let history i := before i++tail i
    let accepted i := (front.output (front.view x (w i).1 (history i))).isSome = true
    let guard i := validateCopies plans 0 (keys i) (mask i) front x (tail i) = true
    let word i := protocolCCZRecordedKeys S V lam C boundary (w i).1 (history i) p
    let read (i : I) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) := protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i) decode
    let pad (i : I) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a (seed i) ∘ R.originalRosterTerminalByLeaf
    (∀ i, (w i).1.drop boundary = referenceTape.drop boundary) →
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) (later i) (log i) (w i)) →
    (∀ i, guard i → accepted i) →
    (∀ i j, accepted i → accepted j → PreparationSelectedTerminalKeysEq v jobs reveals copies (word i) (word j) → read i = read j) →
    ∃ observer : (LeafRows v d jobs → ZMod 2 × ZMod 2) → Den P.n →ₗ[ℂ] (O → ℂ),
      (∀ table, observer table = 0 ∨ ∃ i, accepted i ∧ pad i = table ∧ observer table = read i) ∧
      ∀ i, guard i → observer (pad i) = read i := by
  intro x μ v d c π jobs tapes reveals plans N start bits m seed before keys mask copies R hCols a b
    tail history accepted guard word read pad hSame hWitness hAccept hCut
  let projected (i : I) := originalGraphBinaryPads plans (keys i) (mask i) front x (tail i)
  have hKeyList (i : I) : List.ofFn (seed i).1 = keys i := originalRSPGraphSeed_keyList plans (log i) (w i).1 bits
  have hMask (i : I) : List.ofFn (seed i).2 = mask i := rfl
  have hPad (i : I) : pad i = projected i ∘ R.originalRosterTerminalByLeaf := by
    have h := mbqcOriginalRosterSeed_binaryPads P plans Ref front x start hCols a b (seed i)
    dsimp only at h
    rw [hKeyList i,hMask i] at h
    exact congrArg (fun q => q ∘ R.originalRosterTerminalByLeaf) h
  have hLength (i : I) : (before i).length = start := by
    simp only [before,List.length_append,List.length_singleton,(hWitness i).1,start,N]
  have hLog (i : I) : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) (w i).1 ((before i).map fun row => row.2.take (V.msgBound x)) = log i := by
    have h := (hWitness i).appendBell_log (bell i).1 (bell i).2
    simpa only [before,Prod.eta] using h
  have hWithin (i j : I) (hi : guard i) (hj : guard j) (hp : pad i = pad j) : read i = read j := by
    apply hCut i j (hAccept i hi) (hAccept j hj)
    exact protocolOriginalGraph_selectedTerminalKeys_of_leafPads S front V lam C boundary referenceTape (w i).1 (w j).1 p
      (before i) (before j) (tail i) (tail j) (log i) (log j) hCap R (hSame i) (hSame j)
      (hLength i) (hLength j) (hLog i) (hLog j) ((hPad i).symm.trans (hp.trans (hPad j)))
  let state (i : I) (ρ : Den P.n) := if guard i then ρ else 0
  have hZero (i : I) (hi : ¬ guard i) (ρ : Den P.n) : state i ρ = 0 := if_neg hi
  obtain ⟨observer,hSelect,hRead⟩ := mbqcOriginalSelectedObserver_factor guard pad read state hWithin hZero
  refine ⟨observer,?_,?_⟩
  · intro table
    rcases hSelect table with h | ⟨i,hi,ht,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,hAccept i hi,ht,h⟩
  · intro i hi
    apply LinearMap.ext
    intro ρ
    simpa only [state,if_pos hi] using (hRead i ρ).symm

end

end QSampVerif.HNTest.NativeMeasurement
