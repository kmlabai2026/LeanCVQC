import Theorems.Lem_QSampVerif_NativeSourceLowFixedPath
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse
import Theorems.Lem_QSampVerif_NativeSourceLowPathOrientation
import Theorems.Lem_QSampVerif_NativeSourceCoherentGraphBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11900

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- The physical source-to-graph ket uses the exact first port of its
original retained attempt, including at marked source positions. -/
theorem graphLabels_first {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family) {r N : ℕ} [NeZero r]
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N)
    (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (side : Bool) (copied : Fin (r*r) → Bool)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (v : RSPTagVertex r) :
    let X := {path.orientationHistory hFull hKeep input hInput side with copied := copied}
    let i := Fin.cast hFull.symm (rspTagVertexOrder r v)
    let clock := (windows.before.get i).2
    X.graphLabels marks tags v 0 = (sourceRequestAxes (path.request clock) 0,
      nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0) := by
  intro X i clock
  unfold NativeSourceOrientationHistory.graphLabels
  simp only [Fin.cons_zero]
  change ((keptAtTagVertex r (path.log (r*r)) hKeep v).axes 0,(keptAtTagVertex r (path.log (r*r)) hKeep v).label 0) = _
  rw [path.retainedRow hFull hClock hSchedule hKeep v]

/-- The original graph clear input vector is determined by its public
preparation modes at the active source addresses. -/
theorem graphClearKet_of_modes {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family) {r N m : ℕ} [NeZero r]
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N)
    (hKeep : r*r ≤ (path.log (r*r)).retained.length) (hFit : m ≤ r*r)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (side : Bool) (copied : Fin (r*r) → Bool)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (mode : Fin m → RSPComputationMode)
    (hMode : ∀ j : Fin m,
      let i := j.castLE (hFit.trans hFull.symm.le)
      ∃ c : Fin 4, sourceRequestAxes (path.request (windows.before.get i).2) 0 = (mode j).axis c) :
    let X := {path.orientationHistory hFull hKeep input hInput side with copied := copied}
    let addr := nativeSourceGraphPrefixAddresses hFit
    ∀ w : Qubits m,
      (∏ j : Fin m, (computationSiteLabel (X.graphLabels marks tags (addr (.inl j)) 0).1
        (X.graphLabels marks tags (addr (.inl j)) 0).2).unpadded (w j)) =
      ∏ j : Fin m, (computationSiteLabel ((mode j).axis 0) false).unpadded (w j) := by
  intro X addr w
  apply Finset.prod_congr rfl
  intro j _
  let i := j.castLE (hFit.trans hFull.symm.le)
  have hRank : Fin.cast hFull.symm (rspTagVertexOrder r (addr (.inl j))) = i := by
    rw [nativeSourceGraphPrefixAddresses_active]
    exact Fin.ext rfl
  have h := path.graphLabels_first hFull hClock hSchedule hKeep input hInput side copied marks tags (addr (.inl j))
  dsimp only at h
  rw [hRank] at h
  change X.graphLabels marks tags (addr (.inl j)) 0 = _ at h
  rw [h]
  obtain ⟨c,hAxis⟩ := hMode j
  change sourceRequestAxes (path.request (windows.before.get i).2) 0 = _ at hAxis
  rw [hAxis]
  simp only [computationSiteLabel_unpadded_axis]

/-- The actual grouped source log reads the first private request and
reply of a graph slot at its original chronological retained rank. -/
theorem graphComputationLabels {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family) {r N m : ℕ} [NeZero r]
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N)
    (hFit : m ≤ windows.before.length) (j : Fin m) :
    let i := j.castLE hFit
    let clock := (windows.before.get i).2
    ((path.log (r*r)).retained.reverse.map rspComputationLabel).getD j.val (.computational false) =
      computationSiteLabel (sourceRequestAxes (path.request clock) 0)
        (nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0) := by
  intro i clock
  have hKeep : r*r ≤ (path.log (r*r)).retained.length :=
    ((path.retained_length (r*r) N hClock hSchedule).trans hFull).ge
  let v := (rspTagVertexOrder r).symm (Fin.cast hFull i)
  have hRank : rspTagVertexOrder r v = Fin.cast hFull i := (rspTagVertexOrder r).apply_symm_apply _
  have hJ : j.val < ((path.log (r*r)).retained.reverse.map rspComputationLabel).length := by
    rw [List.length_map,List.length_reverse]
    exact (j.isLt.trans_le hFit).trans_le (hFull ▸ hKeep)
  have hRead := path.retainedRow hFull hClock hSchedule hKeep v
  change keptAtTagVertex r (path.log (r*r)) hKeep v = _ at hRead
  rw [hRank,Fin.cast_cast,Fin.cast_eq_self] at hRead
  have hIndex : ((path.log (r*r)).retained.reverse)[j.val]'(by
      simpa only [List.length_map] using hJ) = keptAtTagVertex r (path.log (r*r)) hKeep v := by
    unfold keptAtTagVertex
    change (path.log (r*r)).retained.reverse.get ⟨j.val,by
      simpa only [List.length_map] using hJ⟩ = _
    apply congrArg (path.log (r*r)).retained.reverse.get
    exact Fin.ext (congrArg Fin.val hRank).symm
  rw [List.getD_eq_getElem _ _ hJ,List.getElem_map,hIndex,hRead]
  exact (computationSiteLabel_record _).symm

/-- In the actual source chronology, the grouped reserved graph rows
and literal original pad tape decode to the same key and mask table as
the finite computation-ticket regrouping. -/
theorem originalGraphSeed_of_graphTickets {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family) {r N : ℕ} [NeZero r]
    (hFull : windows.before.length = r*r) (hClock : windows.flatten = List.range N)
    (hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares path.request) (r*r) N)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ windows.before.length)
    (mode : Fin (mbqcPlanVertices plans) → Bool) (tickets : Fin (mbqcPlanVertices plans) → Ticket)
    (mask : Fin (mbqcPlanVertices plans) → Bool) (pre after : Str) :
    let log := (path.log (r*r)).withCheckedTags r marks tags
    (∀ j : Fin (mbqcPlanVertices plans),
      let i := j.castLE hFit
      let clock := (windows.before.get i).2
      let rowMode : RSPComputationMode := if mode j then .computational else .equatorial
      sourceRequestAxes (path.request clock) 0 = rowMode.axis (bitsEquivFin 2 (tickets j).1.1) ∧
      nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0 = (tickets j).1.2) →
    originalRSPGraphSeed plans log (pre++List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++
      List.ofFn mask++after) pre.length = ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask) := by
  intro log hTicket
  apply originalRSPGraphSeed_of_tickets plans mode tickets mask pre after log
  intro j
  change log.computationLabels.getD j.val (.computational false) = _
  rw [show log = (path.log (r*r)).withCheckedTags r marks tags from rfl,RSPAttemptLog.withCheckedTags_computation]
  change ((path.log (r*r)).retained.reverse.map rspComputationLabel).getD j.val (.computational false) = _
  rw [path.graphComputationLabels hFull hClock hSchedule hFit j]
  obtain ⟨ha,hb⟩ := hTicket j
  rw [ha,hb]
  exact nativeSourceComputationTicketLabel_request (mode j) (tickets j)

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
