import Theorems.Lem_QSampVerif_NativeSourceLowGraphRosterRequests
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphSourceRequest

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open MarkedSourcePrepass
open scoped Classical

/-- On the same canonical raw path, changing the actual original
roster's mode table preserves the score and the entire checked Bell
record. The computation reticketing never changes a tag axis. -/
theorem originalRankedModeRequest_checkedBell {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length) :
    let pick := rspIndexedChoice calibration left.length defect coins
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (_hFull : windows.before.length = r*r)
      (_hRequest : p.request = rspIndexedRequest calibration defect left coins)
      (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let q := {p with request := rspIndexedRequest calibration defect right coins}
    let leftLog := (p.log (r*r)).withCheckedTags r marks tags
    let rightLog := (q.log (r*r)).withCheckedTags r marks tags
    rspAttemptChecks calibration defect (r*r) rightLog = rspAttemptChecks calibration defect (r*r) leftLog ∧
      rspVerifierTagMessage r rightLog = rspVerifierTagMessage r leftLog ∧
      rspTagPrivateLabel r rightLog = rspTagPrivateLabel r leftLog ∧
      ∀ raw, rspTagReplyAccepted r rightLog raw = rspTagReplyAccepted r leftLog raw := by
  intro pick windows family p hFull hRequest marks tags q leftLog rightLog
  let request := rspIndexedRequest calibration defect right coins
  let E := nativeSourceLowWindowLabelsSplit P S κ L windows p.reference family
  let fresh := (E p.raw).2
  have hReplay : p.withFreshLabels request fresh = q := by
    have h : E.symm ((E p.raw).1,fresh) = p.raw := E.symm_apply_apply _
    change {p with request := request, raw := E.symm ((E p.raw).1,fresh)} = q
    rw [h]
  have hPickL : sourceRequestPrepares p.request = pick := by
    rw [hRequest]
    exact nativeSourceIndexedRequest_prepares calibration defect left coins
  have hPickR : sourceRequestPrepares request = pick := by
    refine (nativeSourceIndexedRequest_prepares calibration defect right coins).trans ?_
    exact congrArg (fun k => rspIndexedChoice calibration k defect coins) hLen.symm
  have hSchedule := rspSourceKeepWindows_spec pick (r*r) N
  have hKeep : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
    rw [hPickL]
    exact hSchedule.1
  have hTest (i : ℕ) (h : sourceRequestPrepares p.request i = false) : p.request i = request i := by
    rw [hRequest]
    apply rspIndexedRequest_eq_of_clockAxis calibration defect left right coins coins i hLen (fun _ => rfl) rfl rfl
    exact fun hi => (Bool.false_ne_true (((congrFun hPickL i).symm.trans h).symm.trans hi)).elim
  have hAxes (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ = sourceRequestAxes (p.request (windows.before.get i).2) j.succ := by
    rw [hRequest]
    unfold request rspIndexedRequest rspAttemptRequestAtCount
    rw [hLen]
    split <;> rfl
  have hPublic := p.withFreshLabels_score_bellQuestion_of_requests calibration defect (r*r) N r
    hSchedule.2 hKeep request fresh (hPickL.trans hPickR.symm) hTest
  have hPrivate := p.withFreshLabels_tagLabels_of_requests hFull hSchedule.2 hKeep request fresh (hPickL.trans hPickR.symm)
    hAxes marks tags (fun i j => by rw [hReplay])
  simp only [hReplay] at hPublic hPrivate
  refine ⟨?_,?_,hPrivate,?_⟩
  · simpa only [rightLog,leftLog,RSPAttemptLog.withCheckedTags_score] using hPublic.1
  · simpa only [rightLog,leftLog,RSPAttemptLog.withCheckedTags_question] using hPublic.2
  · intro raw
    unfold rspTagReplyAccepted
    rw [hPrivate]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
