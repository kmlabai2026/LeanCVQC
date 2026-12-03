import Theorems.Lem_QSampVerif_RSPMBQCIdealCompleteness
import Theorems.Lem_QSampVerif_RSPMBQCInputMass
import Theorems.Lem_QSampVerif_RSPRetainedModeReplay
import Theorems.Lem_QSampVerif_RSPAcceptedPrefixKeys
import Theorems.Lem_QSampVerif_RSPMBQCFrontAccept

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval
open scoped Classical

noncomputable section

/-- After an accepted source and Bell transcript, all native MBQC copy
checks have unit probability on the ideal retained data. The retained
source is read through the same mode table as the hidden copy plans. -/
theorem acceptedSource_compact_accepts (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hSource : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)) = true) :
    let m := mbqcPlanVertices plans
    let raw := sourceTrace.map fun row => row.2.take (V.msgBound x)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    let keys := rspMBQCKeyList log m keyTape
    let k := mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum
    runFrom (party next (validateCopies plans sourceTrace.length keys maskTape V x)) (compactMBQCProver (dimensions plans))
      (some [true]) 0 k sourceTrace (appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)) = 1 := by
  intro m raw log keys k
  have hFull : log.retained.length = p.modes.length :=
    rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw hSource
  have hKept : p.side*p.side ≤ log.retained.length := by rw [hFull,hValid.2.2.2.2]
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hM : m ≤ p.side*p.side := by
    rw [← hValid.2.2.2.2,hModes,rspPaddedModes,hArea,List.length_append]
    exact hArea.symm.trans_le (Nat.le_add_right _ _)
  have hAxis := rspRetained_mode_axis_of_modes S p.security p.depth p.bits p.calibration p.defect plans p.modes hModes
    (sourceFirstDecoder p.evalCode) tape raw hM hKept
  have hInitial := appendZeroState_inputKet log plans hKept hM keyTape (m*7) hAxis
  have hNorm : bornWeight (appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)) = 1 :=
    (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKept hM keyTape)
  have hMass := compact_checks_acceptMass plans keys maskTape V x next sourceTrace k (fun a =>
    compactRecords_eq S setup V x tape keyTape maskTape p plans next sourceTrace hCols
      hSetup hValid hPlans hModes hCap hNext hFull.ge a)
  exact (congrArg (runFrom (party next (validateCopies plans sourceTrace.length keys maskTape V x))
    (compactMBQCProver (dimensions plans)) (some [true]) 0 k sourceTrace) hInitial).trans
    (hMass.trans ((congrArg bornWeight hInitial).symm.trans hNorm))

/-- On an ideal retained source branch with an accepted Bell transcript,
the complete placed native MBQC run accepts exactly the routed branch
Born mass, independently of the discarded spectator bank. -/
theorem acceptedSource_placed_accepts {n : ℕ} (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hSource : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)) = true)
    (log : RSPAttemptLog) (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)))
    (hKeep : p.side*p.side ≤ log.retained.length)
    (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex p.side ↪ Fin n) (hOutput : ∀ q z, bank q ≠ output z)
    (data : ℕ) (hOrder : ∀ z, (output z).val = data+(rspTagVertexOrder p.side z).val)
    (unused : QState n)
    (hUnused : ∀ y (z : RSPTagVertex p.side) (j : Fin 9) b,
      unused (Function.update y (bank ((rspTagChosenAttempts p.side log hKeep hb hn) z,j)) b) = unused y)
    (raw : Str) (hCount : mbqcPlanVertices plans ≤ p.side*p.side) (hFit : data+mbqcPlanVertices plans ≤ n)
    (front : List (RoundStep (n+mbqcPlanVertices plans*7))) :
    let m := mbqcPlanVertices plans
    let width := n+m*7
    let keys := rspMBQCKeyList log m keyTape
    let a := validateCopies plans sourceTrace.length keys maskTape V x
    let placed := placedMBQCSteps (n := width) data n (dimensions plans) hFit (Nat.le_refl width)
    let tag := rspTagRoutedStep bank (rspTagChosenAttempts p.side log hKeep hb hn) output hOutput
    let input := chronologicalBankInput p.side log hKeep hb hn bank unused
    let ψ : QState n := fun y => if tag.outW.map y = raw then runLayered tag.circ input y else 0
    let k := mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum
    runFrom (party next a) ⟨width,front ++ (placed.1 ++ placed.2)⟩ (some [true]) front.length k sourceTrace
      (appendZeroState ψ (m*7)) = bornWeight ψ := by
  subst log
  intro m width keys accept placed tag input ψ k
  have h := rspIdealRoutedReply_MBQCContinuation _ hKeep hb hn bank output hOutput data hOrder unused hUnused
    raw keyTape (dimensions plans) hCount hFit front next accept k sourceTrace
  have hMass := acceptedSource_compact_accepts S setup V x tape keyTape maskTape p plans next sourceTrace
    hCols hSetup hValid hPlans hModes hCap hNext hSource
  exact h.trans ((congrArg ((bornWeight ψ) * ·) hMass).trans (mul_one _))

/-- The compiled front decision on every continuation of an accepted
source transcript is the native copy check used in the mass theorem. -/
theorem compiled_accept_after_source {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetupComputable : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side]
        (plans : List MBQCCopyPlan) (sourceTrace tr : Transcript),
        sourceTrace.length = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 →
        tr.take sourceTrace.length = sourceTrace →
        sourceTrace.length+mbqcPlanEdgeRounds plans ≤ tr.length →
        setup (V.view x tape sourceTrace) = p.encode → p.Valid →
        p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        (∀ q ∈ plans, q.Valid) →
        let raw := sourceTrace.map fun row => row.2.take (V.msgBound x)
        let decode := sourceFirstDecoder p.evalCode
        rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw = true →
        let m := mbqcPlanVertices plans
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
        let keys := rspMBQCKeyList log m keyTape
        f (rspPreparedMBQCInput sourceTrace.length (sourceTrace.length+mbqcPlanEdgeRounds plans) m keyTape maskTape
          (V.view x tape tr) plans) = [validateCopies plans sourceTrace.length keys maskTape V x tr] := by
  obtain ⟨f,hf,hSpec⟩ := rspMBQCFrontAccept_polytime hS hSetupComputable
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape p hSide plans sourceTrace tr hLen hPrefix hTime hSetup hValid hModes hPlans raw decode hSource m log keys
  have h := hSpec V x tape keyTape maskTape tr p plans
  dsimp only at h
  rw [← hLen,hPrefix] at h
  have hOut := h hSetup hValid hModes hPlans hTime
  change _ = [_ && validateCopies plans sourceTrace.length keys maskTape V x tr] at hOut
  rw [hSource,Bool.true_and] at hOut
  exact hOut

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
