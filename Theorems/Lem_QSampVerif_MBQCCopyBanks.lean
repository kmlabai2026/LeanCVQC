import Theorems.Lem_QSampVerif_RSPCompactMBQCPlacement
import Theorems.Lem_QSampVerif_MBQCRecordedCopy
import Theorems.Lem_QSampVerif_NativeAdaptiveCopyProduct

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical

namespace MBQCCopyBanks

variable {n : ℕ}

private theorem counts_append (a b : List MBQCDimensions) :
    mbqcVertexCount (a ++ b) = mbqcVertexCount a + mbqcVertexCount b := by
  simp [mbqcVertexCount,List.map_append,List.sum_append]

private theorem counts_take_le (copies : List MBQCDimensions) (k : ℕ) :
    mbqcVertexCount (copies.take k) ≤ mbqcVertexCount copies := by
  calc
    _ ≤ mbqcVertexCount (copies.take k) + mbqcVertexCount (copies.drop k) := Nat.le_add_right _ _
    _ = _ := by rw [← counts_append,List.take_append_drop]

theorem count_after (copies : List MBQCDimensions) (i : Fin copies.length) :
    mbqcVertexCount (copies.take (i.val+1)) = mbqcVertexCount (copies.take i.val) + copies[i].vertices := by
  rw [List.take_succ_eq_append_getElem i.isLt, counts_append]
  rfl

theorem count_order (copies : List MBQCDimensions) (i j : Fin copies.length) (h : i < j) :
    mbqcVertexCount (copies.take i.val) + copies[i].vertices ≤ mbqcVertexCount (copies.take j.val) := by
  rw [← count_after copies i]
  have hTake : (copies.take j.val).take (i.val+1) = copies.take (i.val+1) := by
    rw [List.take_take, Nat.min_eq_left (by omega : i.val+1 ≤ j.val)]
  rw [← hTake]
  exact counts_take_le _ _

/-- Ordered physical coordinates of the copy-local data and its seven
workspace wires per vertex. For every copy both chunks start after the
same public prefix, measured in vertices. -/
def bank (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) (i : Fin copies.length) :
    Fin copies[i].coreWidth ↪ Fin n :=
  let before := mbqcVertexCount (copies.take i.val)
  let d := copies[i]
  have hBefore : before+d.vertices ≤ mbqcVertexCount copies := (count_after copies i).symm ▸ counts_take_le copies (i.val+1)
  mbqcSplitPlacement d.vertices (data+before) (work+before*7) (by omega) (by omega)

theorem bank_val (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) (q : Fin copies[i].coreWidth) :
    (bank data work copies hData hWork i q).val =
      if q.val < copies[i].vertices then data+mbqcVertexCount (copies.take i.val)+q.val
      else work+mbqcVertexCount (copies.take i.val)*7+(q.val-copies[i].vertices) := rfl

/-- Different copy banks share neither a graph qubit nor a message or
work qubit, even when their public geometries differ. -/
theorem bank_disjoint (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i j : Fin copies.length) (hne : i ≠ j) (a : Fin copies[i].coreWidth) (b : Fin copies[j].coreWidth) :
    bank data work copies hData hWork i a ≠ bank data work copies hData hWork j b := by
  have hi : mbqcVertexCount (copies.take i.val)+copies[i].vertices ≤ mbqcVertexCount copies :=
    (count_after copies i).symm ▸ counts_take_le copies (i.val+1)
  have hj : mbqcVertexCount (copies.take j.val)+copies[j].vertices ≤ mbqcVertexCount copies :=
    (count_after copies j).symm ▸ counts_take_le copies (j.val+1)
  have ha : a.val < copies[i].vertices + copies[i].vertices*7 := a.isLt
  have hb : b.val < copies[j].vertices + copies[j].vertices*7 := b.isLt
  intro he
  have hv := congrArg Fin.val he
  rw [bank_val,bank_val] at hv
  rcases lt_or_gt_of_ne hne with hij | hij
  · have h := count_order copies i j hij
    split at hv <;> split at hv <;> omega
  · have h := count_order copies j i hij
    split at hv <;> split at hv <;> omega

private theorem bank_tail (data work : ℕ) (d : MBQCDimensions) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount (d::copies) ≤ work) (hWork : work+mbqcVertexCount (d::copies)*7 ≤ n)
    (hData' : data+d.vertices+mbqcVertexCount copies ≤ work+d.vertices*7)
    (hWork' : work+d.vertices*7+mbqcVertexCount copies*7 ≤ n) (i : Fin copies.length) :
    bank data work (d::copies) hData hWork i.succ =
      bank (data+d.vertices) (work+d.vertices*7) copies hData' hWork' i := by
  apply Function.Embedding.ext
  intro q
  apply Fin.ext
  rw [bank_val,bank_val]
  simp only [show (d::copies)[i.succ].vertices = copies[i].vertices from rfl,Fin.val_succ,
    List.take_succ_cons,mbqcVertexCount_cons]
  split <;> omega

def edgeSteps (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) : List (RoundStep n) :=
  ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).schedule).map (remapStep (bank data work copies hData hWork i))

def terminalSteps (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n)
    (i : Fin copies.length) : List (RoundStep n) :=
  ((MBQCQuantumGrid.affine copies[i].1 copies[i].2).downgradeSchedule).map
    (remapStep (bank data work copies hData hWork i))

/-- This bank-indexed list is the actual placed prover schedule. It runs
all edge sweeps first and all terminal stages afterwards. -/
theorem schedule_eq (data work : ℕ) (copies : List MBQCDimensions)
    (hData : data+mbqcVertexCount copies ≤ work) (hWork : work+mbqcVertexCount copies*7 ≤ n) :
    placedMBQCSteps data work copies hData hWork =
      ((List.ofFn (edgeSteps data work copies hData hWork)).flatten,
        (List.ofFn (terminalSteps data work copies hData hWork)).flatten) := by
  induction copies generalizing data work with
  | nil => rfl
  | cons d ds ih =>
    have hd : data+d.vertices+mbqcVertexCount ds ≤ work+d.vertices*7 := by
      rw [mbqcVertexCount_cons] at hData
      omega
    have hw : work+d.vertices*7+mbqcVertexCount ds*7 ≤ n := by
      rw [mbqcVertexCount_cons,Nat.add_mul] at hWork
      omega
    let tail := placedMBQCSteps (data+d.vertices) (work+d.vertices*7) ds hd hw
    have hTail := ih (data+d.vertices) (work+d.vertices*7) hd hw
    have hE (i : Fin ds.length) : edgeSteps data work (d::ds) hData hWork i.succ =
        edgeSteps (data+d.vertices) (work+d.vertices*7) ds hd hw i := by
      change (MBQCQuantumGrid.affine ds[i].1 ds[i].2).schedule.map
        (remapStep (bank data work (d::ds) hData hWork i.succ)) = _
      rw [bank_tail data work d ds hData hWork hd hw i]
      rfl
    have hT (i : Fin ds.length) : terminalSteps data work (d::ds) hData hWork i.succ =
        terminalSteps (data+d.vertices) (work+d.vertices*7) ds hd hw i := by
      change (MBQCQuantumGrid.affine ds[i].1 ds[i].2).downgradeSchedule.map
        (remapStep (bank data work (d::ds) hData hWork i.succ)) = _
      rw [bank_tail data work d ds hData hWork hd hw i]
      rfl
    change (edgeSteps data work (d::ds) hData hWork 0 ++ tail.1,
        terminalSteps data work (d::ds) hData hWork 0 ++ tail.2) = _
    rw [show tail = _ from hTail]
    simp only [List.ofFn_succ,List.flatten_cons]
    rw [show (fun i => edgeSteps data work (d::ds) hData hWork i.succ) =
      edgeSteps (data+d.vertices) (work+d.vertices*7) ds hd hw from funext hE,
      show (fun i => terminalSteps data work (d::ds) hData hWork i.succ) =
        terminalSteps (data+d.vertices) (work+d.vertices*7) ds hd hw from funext hT]

end MBQCCopyBanks

end QSampVerif
