import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterAcceptance

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private theorem finalizedCopyChecks {L : MBQCCopyLayout} (choice : MBQCCopyChoice)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (before tail : Transcript)
    (hDone : L.firstRound + (brickworkEdges L.rows L.columns).length ≤ before.length) :
    (L.replay choice keys mask V x (before++tail)).accepts L.columns =
      (L.replay choice keys mask V x before).accepts L.columns := by
  let full := L.replay choice keys mask V x (before++tail)
  let part := L.replay choice keys mask V x before
  let src := (List.range (L.columns-1)).flatMap (fun col => (List.range L.rows).map fun row => (row,col))
  have clock (r c : ℕ) (hr : r < L.rows) (hc : c < L.columns-1) :
      L.firstRound + brickworkHorizontalRound L.rows r c < before.length := by
    have hi := (List.getElem?_eq_some_iff.mp (brickworkHorizontalRound_getElem? hr (by omega : c+1 < L.columns))).1
    omega
  have acceptsAt (p : ℕ × ℕ) (hp : p ∈ src) :
      (mbqcHorizontalResult (full.choice.mode p.1 p.2) (full.horizontalKey p.1 p.2)
        (full.initial p.1 (p.2+1)) (full.mask p.1 p.2) (full.report p.1 p.2)).2 =
      (mbqcHorizontalResult (part.choice.mode p.1 p.2) (part.horizontalKey p.1 p.2)
        (part.initial p.1 (p.2+1)) (part.mask p.1 p.2) (part.report p.1 p.2)).2 := by
    obtain ⟨c,hc,rhs⟩ := List.mem_flatMap.mp hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rhs
    have hR := List.mem_range.mp hr
    have hC := List.mem_range.mp hc
    have hPrior := L.horizontalKey_take choice keys mask V x (before++tail) before.length r c hR
      (fun v hV e hE => clock v e hV (hE.trans hC))
    rw [List.take_append_length] at hPrior
    have hKey : full.horizontalKey r c = part.horizontalKey r c := hPrior.symm
    have hIndex := clock r c hR hC
    have hReply : full.report r c = part.report r c := by
      have hRecord : (before++tail).getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) =
          before.getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) := by
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hIndex]
      exact congrArg (fun row : Str × Str => (row.2.take (V.msgBound x)).getD 0 false) hRecord
    rw [hKey,hReply]
    rfl
  apply Bool.eq_iff_iff.mpr
  change src.all _ = true ↔ src.all _ = true
  rw [List.all_eq_true,List.all_eq_true]
  exact ⟨fun h p hp => (acceptsAt p hp).symm.trans (h p hp),fun h p hp => (acceptsAt p hp).trans (h p hp)⟩

/-- The original copy tests at the end of preparation depend on the
completed graph path alone. Every later original terminal or resource
reply may be included in the same accepted transcript. -/
theorem validateCopies_append_after_graph (plans : List MBQCCopyPlan) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (before tail : Transcript)
    (hDone : mbqcPlanEdgeRounds plans ≤ before.length) :
    validateCopies plans 0 keys mask V x (before++tail) = validateCopies plans 0 keys mask V x before := by
  unfold validateCopies
  congr 1
  apply List.map_congr_left
  intro q hq
  have hBound : q.layout.firstRound + (brickworkEdges q.layout.rows q.layout.columns).length ≤ before.length :=
    (by simpa only [MBQCVerifierCopy.rounds,Nat.zero_add] using (mbqcVerifierCopies_bounded 0 plans q hq).2 :
      q.layout.firstRound + (brickworkEdges q.layout.rows q.layout.columns).length ≤ mbqcPlanEdgeRounds plans).trans hDone
  exact finalizedCopyChecks q.choice keys mask V x before tail hBound

end QSampVerif.HNTest.RSPMBQCSharedReplay
