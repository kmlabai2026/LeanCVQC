import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterAcceptance

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

noncomputable section

private theorem rosterReadCut_congr {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} {D E : MBQCOriginalRosterCut plans S k s}
    (h : D = E) (raw : Qubits s.outW.length) (book : MBQCOriginalRosterKeys plans k)
    (a : D.Mask) (b : E.Mask) (hm : HEq a b) :
    let d := D.keys raw (book,a)
    let e := E.keys raw (book,b)
    D.message d.2.1 = E.message e.2.1 ∧
      ((D.select raw + d.2.2.1 ∈ D.accept) ↔ (E.select raw + e.2.2.1 ∈ E.accept)) := by
  subst E
  rw [eq_of_heq hm]
  exact ⟨rfl,Iff.rfl⟩

/-- The joint analytic graph cut and the original retained controller
have the same sent string and private check at the same original raw reply. -/
theorem mbqcOriginalRosterCuts_replay_read {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str)
    (tr : Transcript) (hk : k < mbqcPlanEdgeRounds plans) (hTime : k ≤ tr.length)
    (step : ℕ → RoundStep n) (raw : Qubits (step k).outW.length) (msg : Str)
    (hRecord : tr[k]? = some (msg,List.ofFn raw)) :
    let B := mbqcOriginalRosterReplay plans keys mask V x tr
    let D := mbqcOriginalRosterCuts plans S (V.msgBound x) (fun j => (B j).choice.mode) step
    let K := mbqcOriginalRosterReplayKeys plans k B
    let M := mbqcOriginalRosterReplayMask plans S (V.msgBound x) B step k
    let v := (D k).keys raw (K,M)
    let i := mbqcOriginalEdgeCopy plans hk
    let e := (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]?
    (D k).message v.2.1 = retainedNext plans keys mask V x (tr.take k) ∧
    (((D k).select raw + v.2.2.1 ∈ (D k).accept) ↔ ∀ row col, e = some (.horizontal row col) →
      (mbqcHorizontalResult ((B i).choice.mode row col) ((B i).horizontalKey row col) ((B i).initial row (col+1))
        ((B i).mask row col) ((B i).report row col)).2 = true) := by
  intro B D K M v i e
  let C := mbqcOriginalRosterCutAt plans S hk (V.msgBound x) (fun j => (B j).choice.mode) (step k)
  let maskAt := mbqcOriginalRosterReplayMaskAt plans S hk (V.msgBound x) B (step k)
  let u := C.keys raw (K,maskAt)
  have hD : D k = C := by
    unfold D mbqcOriginalRosterCuts
    rw [dif_pos hk]
  have hm : HEq M maskAt := mbqcOriginalRosterReplayMask_at plans (V.msgBound x) B step k hk
  have hCut : (D k).message v.2.1 = C.message u.2.1 ∧
      ((D k).select raw + v.2.2.1 ∈ (D k).accept ↔ C.select raw + u.2.2.1 ∈ C.accept) :=
    rosterReadCut_congr hD raw K M maskAt hm
  rw [hCut.1,hCut.2]
  have hRows := mbqcOriginalRosterReplay_rows plans keys mask V x tr
  cases hEdge : e with
  | none =>
    have hAt := List.getElem?_eq_getElem (mbqcOriginalEdgeCopy_at plans hk)
    have hImpossible := hEdge.symm.trans hAt
    cases hImpossible
  | some edge =>
    cases edge with
    | horizontal row col =>
      have hRaw := mbqcOriginalRosterReplay_report plans keys mask V x tr hk row col msg raw hRecord hEdge
      have hFields := mbqcOriginalRosterCutAt_replay_horizontal_records (S := S) plans hk (V.msgBound x) B hRows
        (step k) raw hEdge hRaw
      have hMessage := mbqcOriginalRosterReplay_horizontal_send plans keys mask V x tr hk hTime row col hEdge
      refine ⟨hFields.1.trans hMessage.symm,hFields.2.trans ?_⟩
      constructor
      · intro hp row' col' hEq
        cases Option.some.inj hEq
        exact hp
      · intro h
        exact h row col rfl
    | vertical row col =>
      have hFields := mbqcOriginalRosterCutAt_replay_vertical_records (S := S) plans hk (V.msgBound x) B (step k) hEdge
      have hMessage := mbqcOriginalRosterReplay_vertical_send plans keys mask V x tr hk hTime row col hEdge
      refine ⟨(hFields.1 u.2.1).trans hMessage.symm,⟨?_,fun _ => hFields.2 _⟩⟩
      intro _ row' col' hEq
      have hImpossible := Option.some.inj hEq
      cases hImpossible

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
