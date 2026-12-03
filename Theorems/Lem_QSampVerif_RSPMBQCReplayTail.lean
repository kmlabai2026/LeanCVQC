import Theorems.Lem_QSampVerif_RSPMBQCAcceptedSource

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord HonestSourceEval
open scoped Classical

noncomputable section

private theorem layout_replay_append (L : MBQCCopyLayout) (choice : MBQCCopyChoice)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) :
    ({L with firstRound := prior.length+L.firstRound}).replay choice keys mask V x (prior ++ tail) =
      L.replay choice keys mask V x tail := by
  have hGet (r c : ℕ) :
      (prior ++ tail).getD (prior.length+L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) =
        tail.getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      show prior.length+L.firstRound+brickworkHorizontalRound L.rows r c-prior.length =
        L.firstRound+brickworkHorizontalRound L.rows r c by omega,List.getD_eq_getElem?_getD]
  have hReport : (({L with firstRound := prior.length+L.firstRound}).replay choice keys mask V x (prior ++ tail)).report =
      (L.replay choice keys mask V x tail).report := by
    funext r c
    change (((prior ++ tail).getD _ ([],[])).2.take (V.msgBound x)).getD 0 false = _
    rw [hGet r c]
    rfl
  exact congrArg (fun report => {(L.replay choice keys mask V x tail) with report := report}) hReport

private theorem copy_shift (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    copy plans start i = ⟨{(copy plans 0 i).layout with firstRound := start+(copy plans 0 i).layout.firstRound},
      (copy plans 0 i).choice⟩ := by
  simp only [copy_info,Nat.zero_add]

/-- The physical copy replay reads the same pads and replies after
dropping the entire source and Bell prefix. -/
theorem replay_append (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) (i : Fin (dimensions plans).length) :
    replay plans prior.length keys mask V x (prior ++ tail) i = replay plans 0 keys mask V x tail i := by
  unfold replay
  rw [copy_shift plans prior.length i]
  exact layout_replay_append (copy plans 0 i).layout (copy plans 0 i).choice keys mask V x prior tail

theorem validateCopies_append (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) :
    validateCopies plans prior.length keys mask V x (prior ++ tail) = validateCopies plans 0 keys mask V x tail := by
  unfold validateCopies
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,mbqcVerifierCopies_length]
  · intro j hJ _
    let i : Fin (dimensions plans).length := ⟨j,by simpa only [List.length_map,mbqcVerifierCopies_length,dimensions] using hJ⟩
    simp only [List.getElem_map]
    change (replay plans prior.length keys mask V x (prior ++ tail) i).accepts (copy plans prior.length i).layout.columns =
      (replay plans 0 keys mask V x tail i).accepts (copy plans 0 i).layout.columns
    rw [replay_append,copy_cols,copy_cols]

/-- A purely retained-key controller starts its replay immediately after
the Bell report. It uses the same chronological round dispatcher as the
compiled front. -/
def retainedNext (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tail : Transcript) : Str :=
  let copies := mbqcVerifierCopies 0 0 0 plans
  let edges := mbqcPlanEdgeRounds plans
  let empty : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  if tail.length < edges then
    let slot := mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) tail.length
    let q := copies.getD slot.1 empty
    let e := (brickworkEdges q.layout.rows q.layout.columns).getD slot.2 (.vertical 0 0)
    (q.layout.replay q.choice keys mask V x tail).edgeMessage e
  else
    let slot := mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) (tail.length-edges)
    let q := copies.getD slot.1 empty
    let key := (q.layout.replay q.choice keys mask V x tail).outputKey q.layout.columns slot.2
    List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand key.1 key.2)))

private theorem copy_getD (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length)
    (empty : MBQCVerifierCopy) : (mbqcVerifierCopies 0 0 start plans).getD i.val empty = copy plans start i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt)]

/-- The actual compiled controller agrees with the retained-only
controller on every branch, including arbitrary non-honest raw replies.
The statement is purely classical and imposes no restriction on the
quantum state carried by that prefix. -/
theorem frontNext_afterSource (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (prior tail : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans (next (prior ++ tail)))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))).retained.length)
    (hTime : tail.length < mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    next (prior ++ tail) = retainedNext plans keys maskTape V x tail := by
  intro log keys
  let C := mbqcVerifierCopies 0 0 prior.length plans
  let D := mbqcVerifierCopies 0 0 0 plans
  let E := mbqcPlanEdgeRounds plans
  let empty : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hFront := (hNext hValid).2
  rw [List.take_append_length] at hFront
  have hDispatch := hFront hSetup hKept hModes hPlans
  have hLen : (prior ++ tail).length = prior.length+tail.length := List.length_append
  have hClock : (prior ++ tail).length-prior.length = tail.length := by rw [hLen]; omega
  have hEdgeSizes : C.map MBQCVerifierCopy.rounds = D.map MBQCVerifierCopy.rounds :=
    (mbqcVerifierCopies_orderedRounds 0 0 prior.length plans).trans (mbqcVerifierCopies_orderedRounds 0 0 0 plans).symm
  have hTermSizes : C.map MBQCVerifierCopy.terminalRounds = D.map MBQCVerifierCopy.terminalRounds :=
    (terminal_sizes plans prior.length hCols).trans (terminal_sizes plans 0 hCols).symm
  by_cases hBefore : tail.length < E
  · obtain ⟨v,e,hIndex,hEdge,hSent⟩ := hDispatch.1 (by rw [hLen]; omega) (by rw [hLen]; omega)
    let i : Fin (dimensions plans).length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using v.isLt⟩
    let c := copy plans prior.length i
    let d := copy plans 0 i
    let slot := mbqcCopyAtRound (D.map MBQCVerifierCopy.rounds) tail.length
    change (mbqcCopyAtRound (C.map MBQCVerifierCopy.rounds) ((prior ++ tail).length-prior.length)).1 = i.val at hIndex
    change (brickworkEdges c.layout.rows c.layout.columns)[(mbqcCopyAtRound (C.map MBQCVerifierCopy.rounds)
      ((prior ++ tail).length-prior.length)).2]? = some e at hEdge
    rw [hClock,hEdgeSizes] at hIndex hEdge
    have hIndex' : slot.1 = i.val := hIndex
    have hEdge' : (brickworkEdges d.layout.rows d.layout.columns)[slot.2]? = some e := by
      rw [copy_rows,copy_cols] at hEdge ⊢
      exact hEdge
    have hGet (empty : MBQCVerifierCopy) : D.getD slot.1 empty = d := (congrArg (fun j => D.getD j empty) hIndex').trans
      (copy_getD plans 0 i empty)
    have hReplay := replay_append plans keys maskTape V x prior tail i
    change next (prior ++ tail) = (replay plans prior.length keys maskTape V x (prior ++ tail) i).edgeMessage e at hSent
    rw [hReplay] at hSent
    unfold retainedNext
    rw [if_pos hBefore]
    change next (prior ++ tail) = ((D.getD slot.1 empty).layout.replay (D.getD slot.1 empty).choice
      keys maskTape V x tail).edgeMessage ((brickworkEdges (D.getD slot.1 empty).layout.rows
        (D.getD slot.1 empty).layout.columns).getD slot.2 (.vertical 0 0))
    rw [hGet]
    have hWord : (brickworkEdges d.layout.rows d.layout.columns).getD slot.2 (.vertical 0 0) = e := by
      rw [List.getD_eq_getElem?_getD,hEdge']
      rfl
    rw [hWord]
    exact hSent
  · have hFirst : prior.length+E ≤ (prior ++ tail).length := by rw [hLen]; omega
    have hTerm : (prior ++ tail).length-(prior.length+E) < (C.map MBQCVerifierCopy.terminalRounds).sum := by
      rw [terminal_sizes plans prior.length hCols,hLen]
      omega
    obtain ⟨v,row,hIndex,hSent⟩ := hDispatch.2 hFirst hTerm
    let i : Fin (dimensions plans).length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using v.isLt⟩
    let c := copy plans prior.length i
    let d := copy plans 0 i
    let slot := mbqcCopyAtRound (D.map MBQCVerifierCopy.terminalRounds) (tail.length-E)
    change mbqcCopyAtRound (C.map MBQCVerifierCopy.terminalRounds) ((prior ++ tail).length-(prior.length+E)) = (i.val,row) at hIndex
    rw [show (prior ++ tail).length-(prior.length+E) = tail.length-E by rw [hLen]; omega,hTermSizes] at hIndex
    have hAt : slot = (i.val,row) := hIndex
    let word (key : Key) := List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand key.1 key.2)))
    have hReplay := replay_append plans keys maskTape V x prior tail i
    change next (prior ++ tail) = word ((replay plans prior.length keys maskTape V x (prior ++ tail) i).outputKey c.layout.columns row) at hSent
    have hC : c.layout.columns = d.layout.columns := (copy_cols plans prior.length i).trans (copy_cols plans 0 i).symm
    rw [hReplay,hC] at hSent
    unfold retainedNext
    rw [if_neg hBefore]
    change next (prior ++ tail) = word (((D.getD slot.1 empty).layout.replay (D.getD slot.1 empty).choice
      keys maskTape V x tail).outputKey (D.getD slot.1 empty).layout.columns slot.2)
    rw [hAt,copy_getD plans 0 i]
    exact hSent

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
