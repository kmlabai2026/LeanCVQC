import Theorems.Lem_QSampVerif_NativeSourceLowComputationReplies
import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators
import Theorems.Lem_QSampVerif_NativeSourceLowGraphSeedDecode

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- Reticket the graph prefix of an actual raw source cell and retain
the independent first replies outside the graph. The replay reads the
exact initial graph seed when the supplied marked replies match the
physical marked records, and keeps the original score and Bell checks. -/
theorem graphTickets_cell {S : QFHEScheme} {κ L bits N r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode) (hModes : modes.length = r*r)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (plans : List MBQCCopyPlan)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    let K := modes.length
    let m := mbqcPlanVertices plans
    let pick := rspIndexedChoice calibration K defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = r*r),
    let old := rspIndexedRequest calibration defect modes coins
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    ∀ (tickets : Fin m → Ticket) (unused : Fin windows.before.length → Bool),
    let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
    let q := p.withFreshLabels request (p.computationReplies answer)
    let log := (q.log (r*r)).withCheckedTags r marks tags
    let prior := (p.log (r*r)).withCheckedTags r marks tags
    let compatible := ∀ j : Fin m, let i := j.castLE hSlots; (family i).isSome = true →
      nativeSourceLowActiveKeptLabel (family i) (p.raw i).2 0 = (tickets j).1.2
    p.request = old →
    (rspAttemptChecks calibration defect (r*r) log = rspAttemptChecks calibration defect (r*r) prior ∧
      rspVerifierTagMessage r log = rspVerifierTagMessage r prior ∧
      ∀ reply, rspTagReplyAccepted r log reply = rspTagReplyAccepted r prior reply) ∧
    ∀ (mask : Fin m → Bool) (pre after : Str), compatible →
      originalRSPGraphSeed plans log (pre++List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++
        List.ofFn mask++after) pre.length = ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask) := by
  intro K m pick windows family p hSlots hFull old hFit site mode tickets unused request answer q log prior compatible hOld
  have hWindow := rspSourceKeepWindows_spec pick K N
  have hMode : K = r*r := hModes
  have hPickOld : sourceRequestPrepares p.request = pick :=
    (congrArg sourceRequestPrepares hOld).trans (nativeSourceIndexedRequest_prepares calibration defect modes coins)
  have hPickNew : sourceRequestPrepares request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site tickets coins)
  have hKeep (w : NativeSourceLowFixedPath P S κ L windows family) (hw : sourceRequestPrepares w.request = pick) :
      windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares w.request) (r*r) N := by
    rw [hw,← hMode]
    exact hWindow.1
  have hTest (j : ℕ) (hj : sourceRequestPrepares p.request j = false) : p.request j = request j := by
    have hAway : j ∉ Set.range site := by
      rintro ⟨i,hi⟩
      have hMem : site i ∈ rspKeptIndices pick K N := List.getElem_mem (i.isLt.trans_le hFit)
      have hKept := (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
      rw [hPickOld,← hi,hKept] at hj
      contradiction
    exact (congrFun hOld j).trans (originalGraphReticket_request_off calibration defect modes site tickets coins j hAway).symm
  have hTags (i : Fin windows.before.length) (j : Fin 8) :
      sourceRequestAxes (request (windows.before.get i).2) j.succ =
        sourceRequestAxes (p.request (windows.before.get i).2) j.succ := by
    let clock := (windows.before.get i).2
    have h := originalGraphReticket_request calibration defect modes site tickets coins clock
    change request clock = (match old clock with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons _ (Fin.tail axes))) at h
    change sourceRequestAxes (request clock) j.succ = sourceRequestAxes (p.request clock) j.succ
    rw [h,hOld]
    cases old clock <;> rfl
  refine ⟨p.withComputationReplies_guards calibration defect hFull hWindow.2 (hKeep p hPickOld) request answer
    (hPickOld.trans hPickNew.symm) hTest hTags marks tags,?_⟩
  intro mask pre after hCompatible
  apply q.originalGraphSeed_of_graphTickets hFull hWindow.2 (hKeep q hPickNew) marks tags plans hSlots mode tickets mask pre after
  intro j i clock rowMode
  have hSite : site j = clock := originalGraphRetainedAttemptEmbedding_window pick K N m hSlots j
  have hAxis := originalGraphReticket_request_at (N := N) calibration defect modes coins tickets hFit j
  change q.request (site j) = .prepare (Fin.cons _ _) at hAxis
  constructor
  · rw [← hSite,hAxis]
    change (modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1) =
      rowMode.axis (bitsEquivFin 2 (tickets j).1.1)
    unfold rowMode mode
    cases modes.getD j.val .computational <;> rfl
  · have hLabel := p.withComputationReplies_label request answer i
    change nativeSourceLowActiveKeptLabel (family i) (q.raw i).2 =
      (if family i = none then _ else _) at hLabel
    rw [hLabel]
    by_cases hNone : family i = none
    · rw [if_pos hNone,Fin.cons_zero]
      have hIndex : i.val < m := j.isLt
      change (if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i) = _
      rw [dif_pos hIndex]
      rfl
    · rw [if_neg hNone]
      have hMarked : (family i).isSome = true := by cases h : family i <;> simp_all
      exact hCompatible j hMarked

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
