import Theorems.Lem_QSampVerif_RSPMBQCRetainedController
import Theorems.Lem_QSampVerif_RSPMBQCCompactReplay

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open MBQCSharedRecords

noncomputable section

/-- The retained controller dispatches the original edge and terminal
commands on every subsequent raw transcript. -/
theorem retainedNext_dispatch (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    CopyReplayDispatch plans keys mask V x tr 0 (retainedNext plans keys mask V x tr) := by
  let copies := mbqcVerifierCopies 0 0 0 plans
  let E := mbqcPlanEdgeRounds plans
  unfold CopyReplayDispatch
  dsimp only
  simp only [Nat.zero_add,Nat.sub_zero]
  constructor
  · intro _ hBefore
    let sizes := copies.map MBQCVerifierCopy.rounds
    have hSizes : sizes.sum = E := by
      dsimp only [sizes,copies,E,mbqcPlanEdgeRounds]
      rw [mbqcVerifierCopies_orderedRounds]
    have hFit : tr.length < sizes.sum := hSizes.symm ▸ hBefore
    obtain ⟨j,hIndex,hRound⟩ := mbqcCopyAtRound_within hFit
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let es := brickworkEdges copies[i].layout.rows copies[i].layout.columns
    let slot := mbqcCopyAtRound sizes tr.length
    have hLocal : slot.2 < es.length := by
      change slot.2 < (copies.map MBQCVerifierCopy.rounds)[j.val]'j.isLt at hRound
      rw [List.getElem_map] at hRound
      exact hRound
    let e := es[slot.2]
    have hAt := List.getElem?_eq_getElem hLocal
    refine ⟨i,e,hIndex,hAt,?_⟩
    unfold retainedNext
    dsimp only
    rw [if_pos hBefore]
    have hGet (z : MBQCVerifierCopy) : copies.getD slot.1 z = copies[i] := by
      rw [hIndex,List.getD_eq_getElem _ _ i.isLt]
      rfl
    change ((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).edgeMessage
      ((brickworkEdges (copies.getD slot.1 _).layout.rows (copies.getD slot.1 _).layout.columns).getD slot.2 (.vertical 0 0)) = _
    rw [hGet]
    change _ = (copies[i].layout.replay copies[i].choice keys mask V x tr).edgeMessage e
    rw [List.getD_eq_getElem _ _ hLocal]
  · intro hAfter hWithin
    let sizes := copies.map MBQCVerifierCopy.terminalRounds
    obtain ⟨j,hIndex,_⟩ := mbqcCopyAtRound_within (show tr.length-E < sizes.sum from hWithin)
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let slot := mbqcCopyAtRound sizes (tr.length-E)
    refine ⟨i,slot.2,Prod.ext hIndex rfl,?_⟩
    unfold retainedNext
    dsimp only
    rw [if_neg (Nat.not_lt.mpr hAfter)]
    have hGet (z : MBQCVerifierCopy) : copies.getD slot.1 z = copies[i] := by
      rw [hIndex,List.getD_eq_getElem _ _ i.isLt]
      rfl
    change List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm
      (downgradeCommand (((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).outputKey
        (copies.getD slot.1 _).layout.columns slot.2).1
        (((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).outputKey
          (copies.getD slot.1 _).layout.columns slot.2).2))) = _
    rw [hGet]

/-- The retained-key controller accepts an ideal product copy input with
unit probability, independently of the source transcript that supplied
its keys. -/
theorem retainedNext_compact_acceptMass (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    let copies := dimensions plans
    let _m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    runFrom (party (retainedNext plans keys mask V x) (validateCopies plans 0 keys mask V x)) P (some [true]) 0 k [] initial =
      bornWeight initial := by
  intro copies m P k initial
  apply compact_checks_acceptMass plans keys mask V x (retainedNext plans keys mask V x) [] k
  intro a
  have hData : 0 + mbqcVertexCount copies ≤ m := Nat.zero_add _ ▸ le_rfl
  have hWork : m+mbqcVertexCount copies*7 ≤ P.n := le_rfl
  refine adaptiveRecords_eq_of_dispatch plans keys mask V x P (retainedNext plans keys mask V x) 0 [] 0 m hData hWork
    hCols hCap (fun past _ => retainedNext_dispatch plans keys mask V x past) a ?_
  intro placed j hj
  let fields := replay plans 0 keys mask V x ((adaptiveRecords P (retainedNext plans keys mask V x) 0 k a []).map Prod.snd)
  let bank := MBQCCopyBanks.bank 0 m copies hData hWork
  have hLen := congrArg List.length (steps_match 0 m copies hData hWork fields)
  change ((placedRecords bank (jobs copies fields)).map Prod.fst).length = ((placed.1 ++ placed.2).map some).length at hLen
  simp only [List.length_map,placedRecords_length copies bank fields hCols] at hLen
  have hj' : j < (placed.1 ++ placed.2).length := hLen ▸ hj
  let steps := placed.1 ++ placed.2
  change (steps.map some)[j]? = some (steps[0+j]?)
  rw [Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj']
  rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
