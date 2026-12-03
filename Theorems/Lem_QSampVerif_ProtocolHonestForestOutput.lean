import Theorems.Lem_QSampVerif_ProtocolCanonicalOriginalForest
import Theorems.Lem_QSampVerif_ProtocolHonestForestSpec
import Theorems.Lem_QSampVerif_ProtocolHonestPreparedEvent
import Theorems.Lem_QSampVerif_ProtocolTargetHonestEvent
import Theorems.Lem_QSampVerif_ProtocolHonestNativeOutputs

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript QSampVerif.NativeEvalProgram TriorthogonalCCZ
open Distillation RealCompilerLayout RSPMBQCSharedReplay
open scoped Classical

attribute [local irreducible] protocolScale
attribute [local irreducible] Fintype.equivFin
attribute [local irreducible] NativeFixedTranscript.Path

noncomputable section

/-- The physical forest law evaluates each canonical copy branch through
its exact original serialized preparation history. -/
theorem protocolCompactNativeBranchLaw_of_forest
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (base ambient : ℕ) (Q : Prover) (rounds : ℕ) (embed : QState ambient → QState Q.n)
    (hWeight : ∀ φ, bornWeight (embed φ) = bornWeight φ)
    (event : Finset Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let m := mbqcPlanVertices plans
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let later := referenceTape.drop w
    let key := mbqcKeyTape referenceTape w m
    let mask := mbqcMaskTape referenceTape w m
    letI : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (_hM : m ≤ r*r) (_hCap : 1 ≤ front.msgBound x) (_hCols : ∀ i : Fin copies.length, 0 < copies[i].2)
      (_hFit : base+m ≤ ambient) (place : Fin P.n ↪ Fin ambient)
      (_hPlace : ∀ i : Fin P.n, i.val < m → (place i).val = base+i.val),
      ProtocolHonestForestOutputLaw S p front V lam C boundary base later Q rounds embed →
      ProtocolCompactNativeBranchLaw S p front V x later key mask plans Q rounds event
        (fun φ => embed (placeZeroSpectators place φ)) (∑ s ∈ event, compiledTargetLaw lam C (some s)) := by
  intro x boundary plans copies P m p r N w later key mask hM hCapPos hCols hFit place hPlace hForest
  let _ : NeZero r := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
  unfold ProtocolCompactNativeBranchLaw
  intro _m _r axes hAxes labels raw a _log _keys branch _ _ _ tape history hHistory
  let φ : QState P.n := branch.2
  obtain ⟨R,hR⟩ := hForest tape history hHistory.2.2.1 hHistory.1 hHistory.2.1
  obtain ⟨ref,hState⟩ := protocolCanonical_originalForest hFront hCap lam C referenceTape tape history base ambient
    hM hCapPos hCols hFit place hPlace axes hAxes labels raw a hHistory R
  let ψ := placeZeroSpectators place φ
  let next (q : Transcript) := (V.next (V.view x tape q)).take (V.msgBound x)
  let output (q : Transcript) := V.output (V.view x tape q)
  have hExact (sample : Option Str) :
      runFrom (adaptiveParty next output) Q sample (front.rounds x+1) rounds history (embed ψ) =
        bornWeight (embed ψ) * compiledTargetLaw lam C sample := by
    have he : ψ = fourForestState R.originalWirePlacement R.originalColumns ref := hState
    rw [he]
    exact hR ref sample
  have hEvent := runFrom_compiledTargetEvent_of_law Q next output lam C (front.rounds x+1) rounds history (embed ψ) event hExact
  rw [hWeight,bornWeight_placeZeroSpectators] at hEvent
  exact hEvent.trans (mul_comm ..)

private theorem copyPhysicalCoordinates {ambient : ℕ} (m base work : ℕ)
    (fit : base+m ≤ work) (fits : work+m*7 ≤ ambient) (i : Fin (m+m*7)) (h : i.val < m) :
    (mbqcSplitPlacement m base work fit fits i).val = base+i.val := by
  rw [mbqcSplitPlacement_val,if_pos h]

/-- A full native forest law is sufficient for the compact honest suffix
specification on every actual later private tape. -/
theorem protocolHonestPreparedSuffixSpec_of_forest
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound)
    {sourceFn tagFn decode : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id sourceFn) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]
    (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (hCircuit : ∀ lam C, (family lam C).circuit = sourceCircuit)
    (hPrep : Pprep = protocolPreparationFrontProver B M family hCircuit)
    (hBase : ∀ lam C, physicalBase (commonInput lam C) =
      unary (routedComputationBase M.toTM2ComputableAux (protocolPreparationFrontSchedule B M family hCircuit lam C)))
    (lam : ℕ) (C : TargetCircuit)
    (hForest : ProtocolNativeHonestForestLaw (V := V) hFront physicalBase Pprep D lam C) :
    ProtocolHonestPreparedSuffixSpec (V := V) hFront B M D hCircuit lam C := by
  intro referenceTape event x src plans copies m P p N w later key mask A hK d hp hM hData prep placed
    gates reports rounds bounds honest work embed ideal
  let _ : NeZero p.side := ⟨hp.2.2.2.1.ne'⟩
  let pub := protocolPreparationPublicSetup lam C
  let pubN := protocolPreparationPublicAttempts lam C
  let publicCopies := protocolPreparationGeometry lam C
  let base := (physicalBase x).length
  let boundary := (offset x).length
  have hGeo : copies = publicCopies := protocolRosterPlansFromTape_geometry lam C (offset x).length referenceTape
  have ⟨hSide,hCount⟩ := protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo
  have hEq : Pprep lam C = prep := by
    rw [hPrep]
    exact routedProver_congr B M src src rfl pub.side p.side pubN N hSide hCount publicCopies copies hGeo.symm
      hK hK (protocolPreparationPublic_fits lam C) hM
  let origin (r N : ℕ) := routedComputationBase A (rspPublicRoutedSchedule B M src r N hK)
  have hBaseEq : base = routedComputationBase A d := by
    have hOrig : base = origin pub.side pubN := (congrArg List.length (hBase lam C)).trans List.length_replicate
    exact hOrig.trans (congrArg₂ origin hSide hCount)
  let Spec (R : Prover) :=
    let E := sharedEvalBounds D R.n gates reports
    let Q := appendSharedPipeline D.toTM2ComputableAux R.appendDisclosure E rfl rounds
    ProtocolHonestForestOutputLaw S p front V lam C boundary base later Q rounds
      (fun φ => appendZeroState φ (rounds*(E.width D.toTM2ComputableAux-E.data)))
  have hOriginal : Spec (Pprep lam C) := hForest referenceTape
  have hLaw : Spec prep := hEq ▸ hOriginal
  have hWidth : base+m ≤ prep.n := by
    rw [hBaseEq]
    exact (routedComputationBase_fits A d copies hData).trans (Nat.le_add_right _ _)
  have hPlace (i : Fin P.n) (hi : i.val < m) : (placed i).val = base+i.val :=
    (copyPhysicalCoordinates m (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl i hi).trans (congrArg (·+i.val) hBaseEq.symm)
  have hColumns (ds : List MBQCDimensions) (h : ds = protocolPreparationGeometry lam C)
      (i : Fin ds.length) : 0 < ds[i].2 := by
    subst ds
    exact protocolPreparationGeometry_columns lam C _ (List.getElem_mem i.isLt)
  have hPos : 1 ≤ front.msgBound x := by
    have hCapEq : front.msgBound x = p.messageCap := (hFront lam C referenceTape).2.2.2.2.2.2.2.2.1
    rw [hCapEq,protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo]
    unfold rspHonestMessageCap
    omega
  exact protocolCompactNativeBranchLaw_of_forest hFront hCap lam C referenceTape base prep.n honest rounds
    (fun φ => appendZeroState φ work) (fun φ => appendZeroState_bornWeight φ work) event
    hM hPos (hColumns copies hGeo) hWidth placed hPlace hLaw

end

end QSampVerif.HNTest.NativeMeasurement
