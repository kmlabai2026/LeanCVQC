import Theorems.Lem_QSampVerif_RSPMBQCReplayTail
import Theorems.Lem_QSampVerif_MBQCLiveSuffixReplay
import Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontalAccepted

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord

namespace MBQCCopyLayout

/-- The actual original verifier consumes the first clipped bit of any
native raw word. The full reply may have any length and is retained. -/
theorem originalHorizontal_raw {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ)
    (msg : Str) (raw : Qubits width)
    (hTime : past.length = L.firstRound+brickworkHorizontalRound L.rows row c) :
    (L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])).report row c = nativeMBQCClippedFirst (V.msgBound x) raw := by
  change (((past++[(msg,List.ofFn raw)]).getD (L.firstRound+brickworkHorizontalRound L.rows row c) ([],[])).2.take
    (V.msgBound x)).getD 0 false = _
  rw [← hTime,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

private theorem originalHorizontal_report_earlier {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ)
    (msg : Str) (raw : Qubits width)
    (hEarlier : L.firstRound+brickworkHorizontalRound L.rows row c < past.length) :
    (L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])).report row c =
      (L.replay choice keys mask V x past).report row c := by
  let index := L.firstRound+brickworkHorizontalRound L.rows row c
  have hRecord : (past++[(msg,List.ofFn raw)]).getD index ([],[]) = past.getD index ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left hEarlier]
  exact congrArg (fun r : Str × Str => (r.2.take (V.msgBound x)).getD 0 false) hRecord

/-- The command, predecessor key and successor update of one original
horizontal round agree at any complete native reply, including short
and empty replies. No earlier live row uses that reply. -/
theorem originalHorizontal_liveStep {width : ℕ} (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (past : Transcript) (row c : ℕ) (hr : row < L.rows)
    (raw : Qubits width) (hTime : past.length = L.firstRound+brickworkHorizontalRound L.rows row c) :
    let B := L.replay choice keys mask V x past
    let mode := choice.mode row c
    let left := B.horizontalKey row c
    let right := B.initial row (c+1)
    let m := B.mask row c
    let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right m))
    let C := L.replay choice keys mask V x (past++[(msg,List.ofFn raw)])
    let result := mbqcHorizontalResult mode left right m (nativeMBQCClippedFirst (V.msgBound x) raw)
    (C.horizontalKey row c,C.report row c) = (left,nativeMBQCClippedFirst (V.msgBound x) raw) ∧
    C.enteringKey row (c+1) = result.1 ∧
    (∀ r < L.rows, C.liveColumnKey c (row+1) r = (Function.update (B.liveColumnKey c row) row result.1) r) := by
  intro B mode left right m msg C result
  let full := past++[(msg,List.ofFn raw)]
  have hTake : full.take past.length = past := List.take_append_length
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound+brickworkHorizontalRound L.rows r j < past.length := by
    rw [hTime]
    have hRound := brickworkHorizontalRound_before hR hj
    unfold brickworkHorizontalRound at *
    omega
  have hKey (r : ℕ) (hR : r < L.rows) : C.horizontalKey r c = B.horizontalKey r c := by
    have h := L.horizontalKey_take choice keys mask V x full past.length r c hR hPast
    rw [hTake] at h
    exact h.symm
  have hRaw : C.report row c = nativeMBQCClippedFirst (V.msgBound x) raw :=
    L.originalHorizontal_raw choice keys mask V x past row c msg raw hTime
  have hKeep : C.enteringKey row (c+1) = result.1 := by
    rw [MBQCCopyReplay.enteringKey_horizontal, hKey row hr,hRaw]
    rfl
  refine ⟨Prod.ext (hKey row hr) hRaw,hKeep,?_⟩
  intro r hR
  by_cases he : r = row
  · subst r
    rw [Function.update_self,MBQCCopyReplay.liveColumnKey,if_pos (Nat.lt_succ_self row),hKeep]
  · rw [Function.update_of_ne he]
    rcases lt_or_gt_of_ne he with hEarlier | hLater
    · have hAt : L.firstRound+brickworkHorizontalRound L.rows r c < past.length := by
        rw [hTime]
        unfold brickworkHorizontalRound
        omega
      have hSame : C.report r c = B.report r c :=
        L.originalHorizontal_report_earlier choice keys mask V x past r c msg raw hAt
      rw [MBQCCopyReplay.liveColumnKey, if_pos (by omega : r < row+1),
        MBQCCopyReplay.liveColumnKey,if_pos hEarlier,
        MBQCCopyReplay.enteringKey_horizontal,MBQCCopyReplay.enteringKey_horizontal,hKey r hR,hSame]
      rfl
    · rw [MBQCCopyReplay.liveColumnKey,if_neg (by omega : ¬ r < row+1),
        MBQCCopyReplay.liveColumnKey,if_neg (by omega : ¬ r < row),hKey r hR]

end MBQCCopyLayout

namespace HNTest.RSPMBQCSharedReplay

/-- The retained controller sends the raw horizontal opening at the
literal scheduled copy address for arbitrary earlier prover replies. -/
theorem retainedNext_horizontal_at (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (row c : ℕ)
    (hTime : tr.length < mbqcPlanEdgeRounds plans)
    (i : Fin (dimensions plans).length) (offset : ℕ)
    (hSlot : mbqcCopyAtRound ((mbqcVerifierCopies 0 0 0 plans).map MBQCVerifierCopy.rounds) tr.length = (i.val,offset))
    (hEdge : (brickworkEdges (copy plans 0 i).layout.rows (copy plans 0 i).layout.columns)[offset]? =
      some (.horizontal row c)) :
    let B := replay plans 0 keys mask V x tr i
    retainedNext plans keys mask V x tr = List.ofFn (phaseBits
      (mbqcHorizontalInstruction (B.choice.mode row c) (B.horizontalKey row c) (B.initial row (c+1)) (B.mask row c))) := by
  intro B
  have hi : i.val < (mbqcVerifierCopies 0 0 0 plans).length := by
    simpa only [mbqcVerifierCopies_length,dimensions,List.length_map] using i.isLt
  have hCopy (fallback : MBQCVerifierCopy) : (mbqcVerifierCopies 0 0 0 plans).getD i.val fallback = copy plans 0 i :=
    List.getD_eq_getElem _ _ hi
  unfold retainedNext
  rw [if_pos hTime,hSlot]
  simp only [hCopy,List.getD_eq_getElem?_getD,hEdge,Option.getD_some,MBQCCopyReplay.edgeMessage]
  rfl

end HNTest.RSPMBQCSharedReplay

end QSampVerif
