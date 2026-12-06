import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedOutput
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphCut

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- The exact graph seed from the original long pad and mask segments
and the recorded retained source labels. -/
def originalRSPGraphSeed (plans : List MBQCCopyPlan) (log : RSPAttemptLog) (tape : Str) (bits : ℕ) :
    (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool) :=
  let m := mbqcPlanVertices plans
  let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
  (fun i => keys.getD i.val (0,0),fun i => tape.getD (bits+4*m+i.val) false)

/-- The complete original seed replays the same literal chronological
long-key list as the retained source log and graph pad tape. -/
theorem originalRSPGraphSeed_keyList (plans : List MBQCCopyPlan) (log : RSPAttemptLog) (tape : Str) (bits : ℕ) :
    let m := mbqcPlanVertices plans
    List.ofFn (originalRSPGraphSeed plans log tape bits).1 = rspMBQCKeyList log m (mbqcKeyTape tape bits m) := by
  intro m
  let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
  have hn : keys.length = m := by simp only [keys,rspMBQCKeyList,List.length_map,List.length_range]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hn.symm
  · intro i hL hR
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hR

/-- The exact native first graph key table is read from the same
original retained labels and long pad coins as the seeded replay. -/
theorem originalRSPGraphSeed_book (plans : List MBQCCopyPlan) (log : RSPAttemptLog) (tape : Str) (bits : ℕ)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let m := mbqcPlanVertices plans
    let seed := originalRSPGraphSeed plans log tape bits
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let B := mbqcOriginalRosterReplay plans keys (mbqcMaskTape tape bits m) V x tr
    mbqcOriginalRosterReplayKeys plans 0 B = (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1 := by
  intro m seed keys B
  let E := mbqcOriginalRosterInputKeysEquiv plans
  apply E.injective
  rw [Equiv.apply_symm_apply]
  have hBook := mbqcOriginalRosterInputKeysEquiv_replay plans keys (mbqcMaskTape tape bits m) V x tr
  change E (mbqcOriginalRosterReplayKeys plans 0 B) = _ at hBook
  exact hBook

/-- Starting from the paired padded source amplitudes at the actual
post-Bell cut, split the original accepted output into the literal
preparation paths and the later continuation on their signed density. -/
theorem protocolNativeTargetCutOutput_graphSeed_afterBell {O R : Type*} [Fintype O] [DecidableEq O]
    [Fintype R] [DecidableEq R]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bellQuestion bellReply : Str) (decode : Str → Option O) (o : O) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let before := sourceHistory++[(bellQuestion,bellReply)]
    let seed := originalRSPGraphSeed plans log tape bits
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    ∀ (aux : Matrix R R ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans R 0),
      protocolNativeTargetCutOutput front prior V P lam C tape start before decode
        (Matrix.vecMulVec (u.ket book aux) (star (v.ket book aux))) o =
        ∑ a : Path P start e, ∑ d : Path P (start+e) t,
          let path := appendPath P start e t a d
          let stepHistory := adaptiveResourceHistory P next start (e+t) path []
          protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x) (before++stepHistory) decode
            (mbqcOriginalRosterSeedCoherentDensity P plans R front x start a d aux u v seed) o := by
  intro x plans p N start bits m e t before seed next book hReal hKeep aux u v
  have hKeys : List.ofFn seed.1 = rspMBQCKeyList log m (mbqcKeyTape tape bits m) :=
    originalRSPGraphSeed_keyList plans log tape bits
  have hMask : List.ofFn seed.2 = mbqcMaskTape tape bits m := rfl
  obtain ⟨hClock,rowLaw⟩ := protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C tape later sourceHistory
    log bellQuestion bellReply hReal hKeep
  have hMain := protocolNativeTargetCutOutput_graphSeed front prior V P lam C tape start before decode o plans aux u v seed hClock
  dsimp only at hMain
  simp only [hKeys,hMask] at hMain
  apply hMain
  intro a
  obtain ⟨hTr,hK,hAccept⟩ := rowLaw a
  refine ⟨hTr,hK,?_⟩
  intro hTrap
  apply Bool.eq_false_iff.mpr
  intro hYes
  have hAdmit := hAccept.mp hYes
  rw [hTrap,Bool.and_false] at hAdmit
  exact Bool.false_ne_true hAdmit

end

end QSampVerif.HNTest.NativeMeasurement
