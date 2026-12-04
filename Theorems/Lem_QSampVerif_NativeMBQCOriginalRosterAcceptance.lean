import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterControllerKeys
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayRecords

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

noncomputable section

private theorem copyAt_prefix_address (sizes : List ℕ) (u : ℕ) (i : Fin sizes.length) (hi : u < sizes[i]) :
    let k := (sizes.take i.val).sum + u
    k < sizes.sum ∧ mbqcCopyAtRound sizes k = (i.val,u) := by
  induction sizes with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      change u < a at h
      simp only [Fin.val_zero,List.take_zero,List.sum_nil,zero_add,List.sum_cons]
      exact ⟨by omega,by rw [mbqcCopyAtRound,if_pos h]⟩
    · intro h
      have hFit : u < as[j] := h
      obtain ⟨hClock,hAt⟩ := ih j hFit
      let t := (as.take j.val).sum
      change a+t+u < a+as.sum ∧ mbqcCopyAtRound (a::as) (a+t+u) = (j.val+1,u)
      change t+u < as.sum at hClock
      change mbqcCopyAtRound as (t+u) = (j.val,u) at hAt
      refine ⟨by omega,?_⟩
      rw [mbqcCopyAtRound,if_neg (show ¬ a+t+u < a by omega),show a+t+u-a = t+u by omega,hAt]

/-- The concrete global graph clock of every original horizontal
copy check, with the original ordered mixed-width prefix. -/
theorem mbqcOriginalRosterHorizontal_address_at (plans : List MBQCCopyPlan) (i : Fin plans.length) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col+1 < plans[i].shape.columns) :
    let k := ((mbqcOriginalEdgeSizes plans).take i.val).sum + brickworkHorizontalRound plans[i].shape.rows row col
    ∃ hk : k < mbqcPlanEdgeRounds plans,
      mbqcOriginalEdgeCopy plans hk = i ∧
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal row col) := by
  let sizes := mbqcOriginalEdgeSizes plans
  let off := brickworkHorizontalRound plans[i].shape.rows row col
  let j : Fin sizes.length := ⟨i.val,by simp only [sizes,mbqcOriginalEdgeSizes,List.length_map]; exact i.isLt⟩
  have hEdge := brickworkHorizontalRound_getElem? hr hc
  have hFit : off < sizes[j] := by
    have hSize : sizes[j] = (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length :=
      mbqcOriginalEdgeSizes_at plans i
    exact hSize.symm ▸ (List.getElem?_eq_some_iff.mp hEdge).1
  obtain ⟨hK,hAt⟩ := copyAt_prefix_address sizes off j hFit
  let k := (sizes.take j.val).sum+off
  have hk : k < mbqcPlanEdgeRounds plans := hK
  refine ⟨hk,Fin.ext (congrArg Prod.fst hAt),?_⟩
  rw [show mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k = (i.val,off) from hAt]
  exact hEdge

/-- Every original horizontal replay check has its own global native
graph clock, including copies with differing physical dimensions. -/
theorem mbqcOriginalRosterHorizontal_address (plans : List MBQCCopyPlan) (i : Fin plans.length) (row col : ℕ)
    (hr : row < plans[i].shape.rows) (hc : col+1 < plans[i].shape.columns) :
    ∃ k, ∃ hk : k < mbqcPlanEdgeRounds plans,
      mbqcOriginalEdgeCopy plans hk = i ∧
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal row col) :=
  ⟨_,mbqcOriginalRosterHorizontal_address_at plans i row col hr hc⟩

private theorem copyAccepts_iff (B : MBQCCopyReplay) (cols : ℕ) :
    B.accepts cols = true ↔
    ∀ row < B.rows, ∀ col < cols-1, (mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col)
      (B.initial row (col+1)) (B.mask row col) (B.report row col)).2 = true := by
  rw [MBQCCopyReplay.accepts,List.all_eq_true]
  constructor
  · intro h row hr col hc
    exact h (row,col) (List.mem_flatMap.mpr ⟨col,List.mem_range.mpr hc,List.mem_map.mpr ⟨row,List.mem_range.mpr hr,rfl⟩⟩)
  · intro h p hp
    obtain ⟨col,hc,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hs
    exact h row (List.mem_range.mp hr) col (List.mem_range.mp hc)

private theorem validateCopies_roster (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    validateCopies plans 0 keys mask V x tr = true ↔
    ∀ i : Fin plans.length, (mbqcOriginalRosterReplay plans keys mask V x tr i).accepts plans[i].shape.columns = true := by
  let copies := mbqcVerifierCopies 0 0 0 plans
  have hLen : copies.length = plans.length := mbqcVerifierCopies_length ..
  have hAt (j : ℕ) (h : j < copies.length) :
      let i : Fin plans.length := ⟨j,hLen ▸ h⟩
      (copies[j].layout.replay copies[j].choice keys mask V x tr).accepts copies[j].layout.columns =
        (mbqcOriginalRosterReplay plans keys mask V x tr i).accepts plans[i].shape.columns := by
    intro i
    let a : Fin (dimensions plans).length := ⟨j,by simp only [dimensions,List.length_map]; exact i.isLt⟩
    let C := copy plans 0 a
    have hCols : C.layout.columns = plans[i].shape.columns := by
      change (copy plans 0 a).layout.columns = _
      rw [copy_info]
    change (C.layout.replay C.choice keys mask V x tr).accepts C.layout.columns =
      (C.layout.replay C.choice keys mask V x tr).accepts plans[i].shape.columns
    rw [hCols]
  unfold validateCopies
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi : i.val < copies.length := hLen.symm ▸ i.isLt
    rw [← hAt i.val hi]
    exact h _ (List.mem_map.mpr ⟨copies[i.val],List.mem_iff_getElem.mpr ⟨i.val,hi,rfl⟩,rfl⟩)
  · intro h b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    rw [hAt j hj]
    exact h _

/-- Acceptance of the actual retained preparation verifier is the
conjunction at the original horizontal native clocks. -/
theorem mbqcOriginalRosterReplay_accept_iff (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    validateCopies plans 0 keys mask V x tr = true ↔
    ∀ k (hk : k < mbqcPlanEdgeRounds plans),
      let i := mbqcOriginalEdgeCopy plans hk
      let B := mbqcOriginalRosterReplay plans keys mask V x tr i
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal row col) →
      (mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col) (B.initial row (col+1))
        (B.mask row col) (B.report row col)).2 = true := by
  rw [validateCopies_roster]
  constructor
  · intro h k hk i B row col hEdge
    have hGrid := brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,hEdge⟩)
    have hr : row < B.rows := (mbqcOriginalRosterReplay_rows plans keys mask V x tr i).symm ▸ hGrid.1
    have hc : col+1 < plans[i].shape.columns := hGrid.2.2.2
    exact (copyAccepts_iff B _).mp (h i) row hr col (by omega)
  · intro h i
    let B := mbqcOriginalRosterReplay plans keys mask V x tr i
    apply (copyAccepts_iff B _).mpr
    intro row hr col hc
    have hRows := mbqcOriginalRosterReplay_rows plans keys mask V x tr i
    have hr' : row < plans[i].shape.rows := hRows ▸ hr
    obtain ⟨k,hk,hI,hEdge⟩ := mbqcOriginalRosterHorizontal_address plans i row col hr' (by omega : col+1 < plans[i].shape.columns)
    let edge (j : Fin plans.length) :=
      (brickworkEdges plans[j].shape.rows plans[j].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal row col)
    let pass (j : Fin plans.length) :=
      let B := mbqcOriginalRosterReplay plans keys mask V x tr j
      (mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col) (B.initial row (col+1))
        (B.mask row col) (B.report row col)).2 = true
    have hAt : edge (mbqcOriginalEdgeCopy plans hk) := (congrArg edge hI).mpr hEdge
    exact (congrArg pass hI).mp (h k hk row col hAt)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
