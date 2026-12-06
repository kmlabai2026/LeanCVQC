import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLeafInput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalOrder
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedRecords
import Theorems.Lem_QSampVerif_ProtocolSelectedRosterOutput

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v depth bits π jobs tapes

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

def originalRosterJobLeaves (j : Fin jobs.length) :
    PreparationLeafPlacement jobs[j] v base ambient sourceRounds (Plans v depth bits π jobs tapes) :=
  preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j

theorem originalRosterJobLeaves_count (j : Fin jobs.length) : (R.originalRosterJobLeaves j).selected.length = jobs[j].realCopies depth :=
  preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount j

def originalRosterSelectedIndex (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
    Fin (R.originalRosterJobLeaves j).selected.length :=
  Fin.cast (R.originalRosterJobLeaves_count j).symm l

/-- Each selected resource leaf occupies a different original copy,
including the leaves of different physical preparation jobs. -/
def originalRosterLeafCopyEmbedding :
    PreparationRosterLeaf depth jobs ↪ Fin (Plans v depth bits π jobs tapes).length :=
  (preparationRosterCopyEmbedding v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount).trans
    (finCongr (List.length_map _)).toEmbedding

theorem originalRosterLeafCopy_plan (a : PreparationRosterLeaf depth jobs) :
    let plans := Plans v depth bits π jobs tapes
    let tape := preparationRunTapeFromWord jobs[a.1] depth bits (tapes[a.1.val]'(R.rows ▸ a.1.isLt))
    plans[R.originalRosterLeafCopyEmbedding a] = fixedGateSlotCopyPlan (jobs[a.1].preparationSlots v π tape.order) none :=
  preparationRosterCopyEmbedding_plan v depth bits base ambient sourceRounds π jobs tapes keys R.rows R.fits R.keyCount a

private def originalRosterTerminalCoordinate (a : PreparedRosterAddress v depth jobs) : Rows (Plans v depth bits π jobs tapes) :=
  (R.originalRosterJobLeaves a.1).terminalEmbedding (R.originalRosterSelectedIndex a.1 a.2.1,a.2.2)

private theorem originalRosterTerminalCoordinate_wire (a : PreparedRosterAddress v depth jobs) :
    let plans := Plans v depth bits π jobs tapes
    let row := R.originalRosterTerminalCoordinate a
    (R.originalWirePlacement a).val = base+mbqcPlanVertices (plans.take row.1.val)+
      (plans[row.1].shape.columns-1)*plans[row.1].shape.rows+row.2.val :=
  (R.originalRosterJobLeaves a.1).terminalEmbedding_wireValue (R.originalRosterSelectedIndex a.1 a.2.1) a.2.2

/-- The selected graph rows and the authenticated roster read by Four
and CCZ are the same physical rows in the same original order. -/
def originalRosterTerminalEmbedding : PreparedRosterAddress v depth jobs ↪ Rows (Plans v depth bits π jobs tapes) where
  toFun := R.originalRosterTerminalCoordinate
  inj' := by
    intro a b he
    have hA := R.originalRosterTerminalCoordinate_wire a
    have hB := R.originalRosterTerminalCoordinate_wire b
    let addr (row : Rows (Plans v depth bits π jobs tapes)) :=
      let plans := Plans v depth bits π jobs tapes
      base+mbqcPlanVertices (plans.take row.1.val)+(plans[row.1].shape.columns-1)*plans[row.1].shape.rows+row.2.val
    change (R.originalWirePlacement a).val = addr (R.originalRosterTerminalCoordinate a) at hA
    change (R.originalWirePlacement b).val = addr (R.originalRosterTerminalCoordinate b) at hB
    exact R.originalWirePlacement.injective (Fin.ext (hA.trans ((congrArg addr he).trans hB.symm)))

theorem originalRosterTerminalEmbedding_copy (a : PreparedRosterAddress v depth jobs) :
    (R.originalRosterTerminalEmbedding a).1 = R.originalRosterLeafCopyEmbedding ⟨a.1,a.2.1⟩ := rfl

theorem originalRosterTerminalEmbedding_wireValue (a : PreparedRosterAddress v depth jobs) :
    let plans := Plans v depth bits π jobs tapes
    let row := R.originalRosterTerminalEmbedding a
    (R.originalWirePlacement a).val = base+mbqcPlanVertices (plans.take row.1.val)+
      (plans[row.1].shape.columns-1)*plans[row.1].shape.rows+row.2.val :=
  R.originalRosterTerminalCoordinate_wire a

/-- When the input is the physical selected graph factor, the
authenticated resource pad parsed by the original controller is
exactly the corresponding binary key from the common graph row tape. -/
theorem originalRosterTerminalEmbedding_pad
    (pads : Rows (Plans v depth bits π jobs tapes) → ZMod 2 × ZMod 2)
    (hKeys : ∀ j : Fin (Plans v depth bits π jobs tapes).length,
      ∀ r : Fin (Plans v depth bits π jobs tapes)[j].shape.rows,
      let slot := mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds (Plans v depth bits π jobs tapes)) j.val r.val
      keys.getD slot [] = [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)])
    (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) (r : Fin (jobs[j].resourceRows v)) :
    let q := R.originalLeafPads j l.val
    (q.1 r,q.2 r) = pads (R.originalRosterTerminalEmbedding ⟨j,l,r⟩) := by
  intro q
  let L := R.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j l
  let row := L.terminalEmbedding (i,r)
  let copies := mbqcVerifierCopies 0 0 sourceRounds (Plans v depth bits π jobs tapes)
  let first := mbqcTerminalKeyIndex copies (L.copyIndex i).val 0
  let slot := mbqcTerminalKeyIndex copies row.1.val row.2.val
  have hs : slot = first+r.val := by
    change mbqcTerminalKeyIndex copies (L.copyIndex i).val r.val = mbqcTerminalKeyIndex copies (L.copyIndex i).val 0+r.val
    simp only [mbqcTerminalKeyIndex,Nat.add_zero]
  have hWidth : first+(jobs[j]).resourceRows v ≤ keys.length := by
    have hRow := preparationRosterSelected_fits v depth bits base ambient sourceRounds π jobs tapes keys
      R.rows R.fits R.keyCount j L.selected[i] (List.getElem_mem i.isLt)
    obtain ⟨h,hShape,_,hSize⟩ := hRow
    have hFirst : first = mbqcTerminalKeyIndex copies (L.first + L.selected[i]) 0 := rfl
    have hRows : (copies[L.first+L.selected[i]]'h).layout.rows = (jobs[j].dimensions v).1 := congrArg Prod.fst hShape
    change mbqcTerminalKeyIndex copies (L.first+L.selected[i]) 0+(copies[L.first+L.selected[i]]'h).layout.rows ≤ keys.length at hSize
    rw [← hFirst,hRows] at hSize
    exact (Nat.add_le_add_left ((jobs[j]).resourceRows_le v) _).trans hSize
  have hn : i.val < (L.distillationBank keys).length := by rw [PreparationLeafPlacement.distillationBank_length]; exact i.isLt
  have hAt : ((L.distillationBank keys).getD i.val ([],[])).2 = (keys.drop first).take ((jobs[j]).resourceRows v) := by
    rw [List.getD_eq_getElem _ _ hn]
    simp only [PreparationLeafPlacement.distillationBank,List.getElem_ofFn]
    rfl
  have hR : r.val < ((keys.drop first).take ((jobs[j]).resourceRows v)).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have hFit : first+r.val < keys.length := by omega
  have hWord := hKeys row.1 row.2
  change keys.getD slot [] = _ at hWord
  have hGet : ((L.distillationBank keys).getD i.val ([],[])).2.getD r.val [] =
      [decide ((pads row).1 = 1),decide ((pads row).2 = 1)] := by
    rw [hAt,List.getD_eq_getElem _ _ hR,List.getElem_take,List.getElem_drop]
    have hd : keys.getD (first+r.val) [] = [decide ((pads row).1 = 1),decide ((pads row).2 = 1)] := by
      rw [← hs]
      exact hWord
    exact (List.getD_eq_getElem _ _ hFit).symm.trans hd
  change (terminalPauliDigit 0 (((L.distillationBank keys).getD i.val ([],[])).2.getD r.val []),
    terminalPauliDigit 1 (((L.distillationBank keys).getD i.val ([],[])).2.getD r.val [])) = pads row
  rw [hGet]
  have hDigit (a : ZMod 2) : ((decide (a = 1)).toNat : ZMod 2) = a := by decide +revert
  simp only [terminalPauliDigit,List.getD_cons_zero,List.getD_cons_succ,show (0 : Fin 2).val = 0 from rfl,
    show (1 : Fin 2).val = 1 from rfl,hDigit,Prod.eta]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
