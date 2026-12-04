import Theorems.Lem_QSampVerif_BrickworkReportAddress
import Theorems.Lem_QSampVerif_NativeMBQCDirectInterleave

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- A native graph vertex remains in the plaintext chart until its own
horizontal report. Its physical address is never renumbered. -/
def MBQCOriginalLiveVertex (rows cols : ℕ) (done : List BrickworkEdge) :=
  {v : Fin rows × Fin cols // BrickworkEdge.horizontal v.1.val v.2.val ∉ done}

instance (rows cols : ℕ) (done : List BrickworkEdge) : Finite (MBQCOriginalLiveVertex rows cols done) := by
  unfold MBQCOriginalLiveVertex
  infer_instance

private theorem originalMBQCEdge_prev {edges : List BrickworkEdge} {k : ℕ} {e : BrickworkEdge}
    (h : e ∈ edges.take k) : ∃ j < k, edges[j]? = some e := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  have hIdx := (List.getElem?_eq_some_iff.mp hj).1
  have hjk : j < k := hIdx.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  exact ⟨j,hjk,hj⟩

private theorem originalMBQCEdge_now_index {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hr : r < rows) (hc : c+1 < cols) :
    k = brickworkHorizontalRound rows r c :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 (brickworkEdges_nodup _ _)).mp
    (h.trans (brickworkHorizontalRound_getElem? hr hc).symm)

/-- The two vertices of an original horizontal edge are both still live
when its command is sent, including a right endpoint in the last column. -/
theorem mbqcOriginalHorizontal_live {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hr : r < rows) (hc : c+1 < cols) :
    let left : Fin rows × Fin cols := (⟨r,hr⟩,⟨c,by omega⟩)
    let right : Fin rows × Fin cols := (⟨r,hr⟩,⟨c+1,hc⟩)
    (BrickworkEdge.horizontal left.1.val left.2.val ∉ (brickworkEdges rows cols).take k) ∧
      (BrickworkEdge.horizontal right.1.val right.2.val ∉ (brickworkEdges rows cols).take k) := by
  intro left right
  constructor
  · intro hm
    obtain ⟨j,hj,hAt⟩ := originalMBQCEdge_prev hm
    have hjk : j = k := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hAt).1 (brickworkEdges_nodup _ _)).mp
      (hAt.trans h.symm)
    omega
  · intro hm
    obtain ⟨j,hj,hAt⟩ := originalMBQCEdge_prev hm
    have hGrid := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨j,hAt⟩)
    have hRight : c+1+1 < cols := hGrid.2.2.2
    have hIdx : k = brickworkHorizontalRound rows r c := originalMBQCEdge_now_index h hr hc
    have hJ : j = brickworkHorizontalRound rows r (c+1) := originalMBQCEdge_now_index hAt hr hRight
    have hPrior := brickworkHorizontalRound_before hr (Nat.lt_succ_self c)
    unfold brickworkHorizontalRound at hJ
    change brickworkHorizontalRound rows r c < (brickworkEdges rows (c+1+1)).length at hPrior
    omega

/-- Extending the prefix by the literal horizontal edge deletes exactly
its left vertex from the live chart. -/
def mbqcOriginalLive_remove (rows cols : ℕ) (done : List BrickworkEdge) (left : Fin rows × Fin cols) :
    MBQCOriginalLiveVertex rows cols (done ++ [.horizontal left.1.val left.2.val]) ≃
      {v : MBQCOriginalLiveVertex rows cols done // v.val ≠ left} where
  toFun l := ⟨⟨l.val,fun h => l.property (List.mem_append_left _ h)⟩,fun h => by
    apply l.property
    apply List.mem_append_right done
    change l.val = left at h
    rw [h]
    exact List.mem_cons_self⟩
  invFun l := ⟨l.val.val,fun h => by
    rcases List.mem_append.mp h with he | he
    · exact l.val.property he
    · have hEdge := List.mem_singleton.mp he
      injection hEdge with hRow hCol
      exact l.property (Prod.ext (Fin.ext hRow) (Fin.ext hCol))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An unmeasured vertical command changes no live vertex. -/
def mbqcOriginalLive_vertical (rows cols : ℕ) (done : List BrickworkEdge) (row col : ℕ) :
    MBQCOriginalLiveVertex rows cols (done ++ [.vertical row col]) ≃ MBQCOriginalLiveVertex rows cols done where
  toFun l := ⟨l.val,fun h => l.property (List.mem_append_left _ h)⟩
  invFun l := ⟨l.val,fun h => by simp [List.mem_append,l.property] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- After the complete native graph edge sweep, the original terminal
basis consists of exactly one retained last-column vertex per row. -/
def mbqcOriginalLive_terminal (rows cols : ℕ) (hc : 0 < cols) :
    MBQCOriginalLiveVertex rows cols (brickworkEdges rows cols) ≃ Fin rows where
  toFun v := v.val.1
  invFun r := ⟨(r,⟨cols-1,by omega⟩),fun h => by
    have hGrid := brickworkEdges_inGrid rows cols h
    have hCol := hGrid.2.2.2
    change cols-1+1 < cols at hCol
    omega⟩
  left_inv v := by
    apply Subtype.ext
    change (v.val.1, ⟨cols-1,by omega⟩) = v.val
    apply Prod.ext
    · rfl
    apply Fin.ext
    change cols-1 = v.val.2.val
    have h : ¬ v.val.2.val+1 < cols := fun hj => v.property
      (List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? v.val.1.isLt hj⟩)
    have hCol := v.val.2.isLt
    omega
  right_inv _ := rfl

private abbrev WordBit := Fin 1 → ZMod 2

/-- Removing the consumed vertex agrees with dropping its coordinate
from the original live table, including the unchanged spectator basis. -/
noncomputable def mbqcOriginalHorizontalSplit {rows cols : ℕ} {done : List BrickworkEdge}
    (left : MBQCOriginalLiveVertex rows cols done) (S : Type*) :
    ((MBQCOriginalLiveVertex rows cols done → Bool) × S) ≃ WordBit ×
      ((MBQCOriginalLiveVertex rows cols (done ++ [.horizontal left.val.1.val left.val.2.val]) → Bool) × S) :=
  let e := (mbqcOriginalLive_remove rows cols done left.val).trans
    (Equiv.subtypeEquivRight fun _ => not_congr Subtype.val_injective.eq_iff)
  (((Equiv.funSplitAt left Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)).trans
    (nativeMBQCMeasuredBit.symm.prodCongr ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).prodCongr (Equiv.refl S)))

theorem mbqcOriginalHorizontalSplit_apply {rows cols : ℕ} {done : List BrickworkEdge}
    (left : MBQCOriginalLiveVertex rows cols done) (S : Type*)
    (s : (MBQCOriginalLiveVertex rows cols done → Bool) × S) :
    mbqcOriginalHorizontalSplit left S s =
      (nativeMBQCMeasuredBit.symm (s.1 left),fun a => s.1 ((mbqcOriginalLive_remove rows cols done left.val) a).val,s.2) := rfl

/-- The chronological live basis for an original copy, retaining any
arbitrary earlier ciphertext register and reference in `S`. -/
abbrev MBQCOriginalCopyBasis (rows cols : ℕ) (S : Type*) (k : ℕ) :=
  (MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool) × S

noncomputable instance (rows cols : ℕ) (S : Type*) [Fintype S] (k : ℕ) : Fintype (MBQCOriginalCopyBasis rows cols S k) :=
  Fintype.ofFinite _

private theorem mbqcOriginal_edge_prefix {rows cols k : ℕ} {e : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some e) :
    (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [e] := by
  obtain ⟨hk,hEdge⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,hEdge]

/-- At each actual measured native copy edge, the physical plaintext
input has exactly the consumed bit plus the live successor chart. -/
noncomputable def mbqcOriginalCopyMeasuredEquiv {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    MBQCOriginalCopyBasis rows cols S k ≃ WordBit × MBQCOriginalCopyBasis rows cols S (k+1) := by
  have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hIn.1
  have hc : c+1 < cols := hIn.2.2.2
  let left : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) :=
    ⟨(⟨r,hr⟩,⟨c,by omega⟩),(mbqcOriginalHorizontal_live h hr hc).1⟩
  let hEdge := mbqcOriginal_edge_prefix h
  unfold MBQCOriginalCopyBasis
  rw [hEdge]
  exact mbqcOriginalHorizontalSplit left S

/-- A native vertical edge acts on the original basis without consuming
or renaming a live coordinate. -/
noncomputable def mbqcOriginalCopyVerticalEquiv {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    MBQCOriginalCopyBasis rows cols S (k+1) ≃ MBQCOriginalCopyBasis rows cols S k := by
  unfold MBQCOriginalCopyBasis
  rw [mbqcOriginal_edge_prefix h]
  exact (Equiv.arrowCongr (mbqcOriginalLive_vertical rows cols _ r c) (Equiv.refl Bool)).prodCongr (Equiv.refl S)

/-- The complete public original copy layout, with zero measured width
on the vertical commands and on later terminal conversions. -/
noncomputable def mbqcOriginalCopyReferenceLayout (rows cols : ℕ) (S : Type*) (k : ℕ) :
    NativeMBQCReferenceLayout (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S (k+1)) := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) => exact .measured (mbqcOriginalCopyMeasuredEquiv S h).symm
  | some (.vertical r c) => exact .raw (mbqcOriginalCopyVerticalEquiv S h)
  | none =>
    have hk : (brickworkEdges rows cols).length ≤ k := List.getElem?_eq_none_iff.mp h
    have hEq : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k :=
      (List.take_of_length_le (hk.trans (Nat.le_succ k))).trans (List.take_of_length_le hk).symm
    exact .raw (Equiv.cast (congrArg (fun l => (MBQCOriginalLiveVertex rows cols l → Bool) × S) hEq))

end QSampVerif
