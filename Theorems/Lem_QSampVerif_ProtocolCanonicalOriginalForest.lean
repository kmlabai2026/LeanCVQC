import Theorems.Lem_QSampVerif_ProtocolCanonicalFourForest
import Theorems.Lem_QSampVerif_ProtocolCanonicalRecordedKeys
import Theorems.Lem_QSampVerif_ProtocolCanonicalFinishIdeal
import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open MBQCSharedRecords Distillation TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale NativeFixedTranscript.Path

noncomputable section

private theorem paddedCopyMode_compatible {r : ℕ} (plans : List MBQCCopyPlan) (depth : ℕ)
    (hM : mbqcPlanVertices plans ≤ r*r) (axes : Fin (r*r) → Fin 9 → Axis)
    (compatible : ∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 =
      ((rspPaddedModes depth (rspCopyModes (plans.map MBQCCopyPlan.shape))).getD i.val .computational).axis c) :
    ∀ i : Fin (mbqcPlanVertices plans), ∃ c : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis c := by
  intro i
  obtain ⟨c,hc⟩ := compatible (Fin.castLE hM i)
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  rw [Fin.val_castLE,rspPaddedModes,List.getD_append _ _ _ _ (hArea.symm ▸ i.isLt)] at hc
  exact ⟨c,hc⟩

/-- The authenticated forest on an accepted canonical branch is the
literal input of the original first distillation round. Its roster
uses the actual tape and terminal key log of the realizing history. -/
theorem protocolCanonical_originalForest
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (referenceTape tape : Str) (history : Transcript) (base ambient : ℕ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let jobs := protocolPreparationJobs lam C
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let m := mbqcPlanVertices plans
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (_hM : m ≤ r*r) (_hPos : 1 ≤ front.msgBound x) (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
      (_hFit : base+m ≤ ambient) (place : Fin P.n ↪ Fin ambient)
      (_hPlaces : ∀ i : Fin P.n, i.val < m → (place i).val = base+i.val)
      (axes : Fin (r*r) → Fin 9 → Axis),
      (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
      ∀ (labels : Fin (r*r) → Qubits 9) (raw : Str)
        (a : Path (compactMBQCProver (dimensions plans)) 0 (compactMBQCProver (dimensions plans)).steps.length),
        let branch := retainedCanonicalCopyBranch plans front x key mask axes labels a
        ProtocolPreparedFinishHistory S p front V x (referenceTape.drop w) (List.ofFn fun i => (axes i,labels i))
          (protocolFinishRaw (V.msgBound x) (([],raw)::branch.1)) (tape,history) →
        ∀ R : FourRosterReplay v depth bits base ambient start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
          (protocolPrivatePermutation lam C boundary tape) jobs (protocolPreparationRunTapes lam C boundary tape)
          (protocolCCZRecordedKeys S V lam C boundary tape history p),
        ∃ ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ,
          placeZeroSpectators place branch.2 = fourForestState R.originalWirePlacement R.originalColumns ref := by
  intro x boundary μ v depth bits jobs plans copies P m p r N w start key mask hM hPos hCols hFit place hPlaces axes hAxes
    labels raw a branch hHistory R
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  let π := protocolPrivatePermutation lam C boundary referenceTape
  let runs := protocolPreparationRunTapes lam C boundary referenceTape
  let prior : Transcript := List.replicate start ([],[])
  let gates := protocolFourGateSlots lam C
  let reports := protocolFourReportSlots lam C
  let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
  let keys := rspMBQCKeyList log m key
  let next := retainedNext plans keys mask front x
  let records := adaptiveRecords P next 0 P.steps.length a []
  let post := records.map Prod.snd
  let originalCopies := mbqcVerifierCopies 0 0 prior.length plans
  let words := (List.range (originalCopies.map MBQCVerifierCopy.terminalRounds).sum).map
    (mbqcTerminalKeyAt (prior.length+mbqcPlanEdgeRounds plans) originalCopies keys mask front x (prior++post))
  have hPrior : prior.length = start := List.length_replicate
  have hModes := paddedCopyMode_compatible plans p.defect hM axes hAxes
  have hShape : plans = preparationRosterPlans v depth bits π jobs runs := rfl
  have hRows : jobs.length = runs.length := (protocolPreparationRunTapes_length lam C boundary referenceTape).symm
  have hv : 1 ≤ v := protocolAuthLevel_positive lam C
  have hForest := retainedRoster_compactForestInput v depth bits base ambient gates reports hv π jobs runs hRows hFit
    (protocolFourSlots_fit lam C) front x key mask prior hPos axes (fun i => List.ofFn (labels i)) hM hModes hCols a place hPlaces
  have hPost : branch.1 = post := by
    unfold branch retainedCanonicalCopyBranch
    exact (congrArg Prod.fst (adaptivePath_eq_replay P next 0 P.steps.length a []
      (appendZeroState (rspMBQCPaddedInput log m key) (m*7)))).trans (List.nil_append _)
  have hReady : ProtocolPreparedFinishHistory S p front V x (referenceTape.drop w) (List.ofFn fun i => (axes i,labels i))
      (protocolFinishRaw (V.msgBound x) (([],raw)::post)) (tape,history) := by rwa [← hPost]
  have hKeys := protocolPreparedFinish_recordedKeys hFront hCap lam C referenceTape tape history prior post raw
    axes labels hPrior hReady
  obtain ⟨hPermTape,hRuns⟩ := protocolPreparationTapes_eq_of_drop lam C w boundary tape referenceTape
    (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hHistory.2.2.1
  have hPermutation : protocolPrivatePermutation lam C boundary tape = π := by
    unfold π protocolPrivatePermutation
    rw [hPermTape]
  let R₀ : FourRosterReplay v depth bits base ambient start gates reports π jobs runs words :=
    ⟨hRows,hFit,by simp only [words,originalCopies,hPrior,List.length_map,List.length_range]; exact le_rfl,
      fun _ hw => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw; exact le_rfl,protocolFourSlots_fit lam C⟩
  have hInput : ∃ ref : ({i : Fin ambient // i ∉ Set.range R₀.originalWirePlacement} → Bool) → ℂ,
      placeZeroSpectators place branch.2 = fourForestState R₀.originalWirePlacement R₀.originalColumns ref := by
    have hTransfer (s : ℕ) (h : prior.length = s)
        (R' : FourRosterReplay v depth bits base ambient s gates reports π jobs runs words) :
        (∃ ref : ({i : Fin ambient // i ∉ Set.range R'.originalWirePlacement} → Bool) → ℂ,
          placeZeroSpectators place branch.2 = fourForestState R'.originalWirePlacement R'.originalColumns ref) := by
      subst s
      exact hForest
    exact hTransfer start hPrior R₀
  have hMove (π' : Equiv.Perm (Fin (3*7^v))) (runs' words' : List Str)
      (hPi : π' = π) (hR : runs' = runs) (hW : words' = words)
      (R' : FourRosterReplay v depth bits base ambient start gates reports π' jobs runs' words') :
      ∃ ref : ({i : Fin ambient // i ∉ Set.range R'.originalWirePlacement} → Bool) → ℂ,
        placeZeroSpectators place branch.2 = fourForestState R'.originalWirePlacement R'.originalColumns ref := by
    subst π' runs' words'
    have hSame : R' = R₀ := by cases R'; cases R₀; rfl
    rw [hSame]
    exact hInput
  exact hMove _ _ _ hPermutation hRuns hKeys R

end

end QSampVerif.HNTest.NativeMeasurement
