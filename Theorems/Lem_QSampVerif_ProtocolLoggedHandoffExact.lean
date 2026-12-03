import Theorems.Lem_QSampVerif_ProtocolLoggedResourceBank
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_ProtocolCCZFrontAcceptedLayout
import Theorems.Lem_QSampVerif_RSPAcceptedTerminalBank

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ
attribute [local irreducible] protocolScale

/-- The logged handoff program can replace the original decryption-based
bank callback on every accepted physical preparation transcript.
Its only source-side input is the chronological retained summary. -/
theorem protocolLoggedResourceBank_exact {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource geometry physicalBase original : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase original)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)),
        let x := commonInput lam C
        let boundary := (offset x).length
        let plans := protocolRosterPlansFromTape lam C boundary tape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceRounds := 2*N+1
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let m := mbqcPlanVertices plans
        let first := sourceRounds+mbqcPlanEdgeRounds plans
        let copies := mbqcVerifierCopies 0 0 sourceRounds plans
        let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
        let log := protocolSourceLogOf S p (V.msgBound x) tape (tr.take sourceRounds)
        let perm := wireList (List.ofFn (protocolPrivatePermutation lam C boundary tape))
        let prep := tup [rspLoggedPreparedMBQCInput sourceRounds first m (mbqcKeyTape tape sourceBits m)
          (mbqcMaskTape tape sourceBits m) (V.view x tape tr) plans log,unary total]
        V.msgBound = front.msgBound → front.rounds x ≤ tr.length →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true →
        f (tup [perm,x,unary boundary,tape,physicalBase x,prep]) = original (V.view x tape tr) := by
  obtain ⟨f,hPPT,hf⟩ := protocolLoggedResourceBank_polytime
  refine ⟨f,hPPT,?_⟩
  intro V lam C tape tr x boundary plans p N sourceRounds sourceBits m first copies total log perm prep hCap hLen hAccept
  obtain ⟨hGeo,hBase,hFit⟩ := hLayout lam C
  let base := (physicalBase x).length
  let ambient := (Pprep lam C).n
  have hWires : base+m ≤ ambient := hFit tape
  obtain ⟨_,hBank⟩ := protocolCCZBank_fromAcceptedFront hFront hAuth hCap lam C tape tr base ambient
    hGeo hBase hWires hLen hAccept
  have hTotal : total = ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := by
    change ((mbqcVerifierCopies 0 0 sourceRounds plans).map MBQCVerifierCopy.terminalRounds).sum = _
    rw [mbqcVerifierCopies_terminalRounds,protocolRosterPlansFromTape_geometry lam C boundary tape]
  obtain ⟨_,_,_,hValid,_,_,hClock,_,hWidth,hReplay⟩ := hFront lam C tape
  have hAt : front.rounds x = first+total := by
    change front.rounds x = sourceRounds+mbqcPlanEdgeRounds plans+total
    rw [hTotal]
    exact hClock
  have hFull : first+total ≤ tr.length := hAt ▸ hLen
  let past := tr.take (front.rounds x)
  have hPast : past.length = front.rounds x := by
    change (tr.take (front.rounds x)).length = front.rounds x
    rw [List.length_take,Nat.min_eq_left hLen]
  have hBefore : first ≤ past.length := by rw [hPast,hAt]; exact Nat.le_add_right ..
  have hCrop : past.take sourceRounds = tr.take sourceRounds := by
    change (tr.take (front.rounds x)).take sourceRounds = _
    have hc : sourceRounds ≤ front.rounds x := by rw [hAt]; exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    rw [List.take_take,Nat.min_eq_left hc]
  let raw := (tr.take sourceRounds).map fun row => row.2.take (V.msgBound x)
  have hNe : NeZero p.side := ⟨hValid.2.2.2.1.ne'⟩
  let src := @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side hNe p.modes
    (sourceFirstDecoder p.evalCode) tape raw
  have hOut := (hReplay past).2.2 hBefore
  have hWidth' : front.msgBound x = p.messageCap := hWidth
  rw [← hWidth',← hCap,hCrop] at hOut
  have hOut' : front.output (front.view x tape past) = if src && _ then some [] else none := hOut
  have hSrc : src = true := by
    change (front.output (front.view x tape past)).isSome = true at hAccept
    rw [hOut'] at hAccept
    cases hs : src
    · simp only [hs,Bool.false_and,Bool.false_eq_true,if_false,Option.isSome_none] at hAccept
    · rfl
  have hRetained : log.retained.length = p.modes.length :=
    @rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side hNe p.modes
      (sourceFirstDecoder p.evalCode) tape raw hSrc
  have hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) := rfl
  have hModesLen : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hKeeps : m ≤ log.retained.length := by
    rw [hRetained,hModes,rspPaddedModes_length,hModesLen]
    exact (le_max_right p.defect m).trans (rspGridSide_least _).1
  rw [hBase]
  exact (hf V lam C tape (mbqcKeyTape tape sourceBits m) (mbqcMaskTape tape sourceBits m) perm tr
    sourceRounds boundary base ambient log hKeeps hFull hWires).trans hBank.symm

end QSampVerif.HNTest.NativeMeasurement
