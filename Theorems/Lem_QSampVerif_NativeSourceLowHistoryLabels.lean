import Theorems.Lem_QSampVerif_NativeSourceLowLabelMatch
import Theorems.Lem_QSampVerif_NativeSourceLowActiveRaw

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- On every complete actual low-source response history, the
pristine calls use the checked and unchecked private labels of
the original grouped Bell log. Every marked record stays in place. -/
theorem nativeSourceLowHistory_labels {r : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (hLen : windows.before.length = r*r) (attempts : ℕ) (hOrder : windows.flatten = List.range attempts)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9)
    (family : Fin windows.before.length → Option SourceDefectFamily) (right : Bool)
    {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L P.n r I)
    (first next : (k : ℕ) → RoundStep (nativeSourceWidth P.n k))
    (raw : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i))
    (out : List NativeSourcePublicRecord)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares request) (r*r) out.length)
    (hLog : x.log = nativeSourceGroupedLog (r*r) request out)
    (marks : Finset (RSPTagVertex r)) (v : RSPTagVertex r) (hv : v ∉ marks)
    (hvIdeal : family (Fin.cast hLen.symm (rspTagVertexOrder r v)) = none) (j : Fin 9) :
    let N := windows.before.length
    let axes (k : ℕ) (_ : List NativeSourcePublicRecord) := sourceRequestAxes (request (windows.before[k]?.getD ([],0)).2)
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let W (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (next i.val) decode (fun k _ => request k)
        anchor reference axes (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) u)
    let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
    let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let J := (W i (raw i) (history i.val)).ideal
    let a := (rspCheckedTagAssignments r marks (rspTagPrivateLabel r x.log)).1
    history N <+: out → x.labels marks a v j = (J.choice.axes j,J.label j) := by
  intro N axes R W history i J a hTail
  let before (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) :=
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k.val decode (fun m _ => request m))
      (windows.before.get k).1 h u.1).1
  let G (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) (row : NativeSourcePublicRecord) :=
    family k = none → row.2.2 = (W k u h).ideal.label ∧ (W k u h).ideal.choice.axes = axes k (before k u h)
  have hPrefix (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) : h <+: before k u h :=
    nativeSourceOriginalRawWindowPath_preservesPrefix P S κ L k.val decode (fun m _ => request m)
      (windows.before.get k).1 h u.1
  have hLength (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) :
      (before k u h).length = h.length + (windows.before.get k).1.length :=
    nativeSourceOriginalRawWindowPath_length P S κ L k.val decode (fun m _ => request m)
      (windows.before.get k).1 h u.1
  have hRecord (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) :
      ∃ row, (W k u h).record = before k u h ++ [row] ∧ G k u h row := by
    have hActive : (W k u h).active = true := by
      exact nativeSourceLowActiveWindowBranch_active P S κ L k.val (first k.val) (next k.val)
        decode (fun m _ => request m) anchor reference axes (family k) right (windows.before.get k).1 h u
    obtain ⟨row,hRow,_,hGood⟩ := nativeSourceLowWindowBranch_record P S κ L k.val (first k.val) (next k.val)
      decode (fun m _ => request m) anchor reference axes (family k) right (windows.before.get k).1 h
      (nativeSourceLowActiveWindowRaw_toRaw (P := P) u) hActive
    exact ⟨row,hRow,hGood⟩
  let pre := before i (raw i) (history i.val)
  obtain ⟨_,hPreLen,row,hRow,hGood⟩ := nativeSourceRecordedHistory_windowShape windows before (fun k u h => (W k u h).record)
    G hPrefix hLength hRecord raw i
  have hIndex : pre.length = (windows.before.get i).2 := hPreLen.trans (rspKeepWindows_before_index windows attempts hOrder i).symm
  have hG : row.2.2 = J.label ∧ J.choice.axes = axes i pre := hGood hvIdeal
  have hAxes : J.choice.axes = sourceRequestAxes (request pre.length) := by
    rw [hG.2,hIndex]
    unfold axes
    rw [List.getElem?_eq_getElem i.isLt]
    rfl
  exact nativeSourceOrientationLabels_of_retainedRow x request out windows hLen hWindows hLog marks v hv
    pre row (hRow.trans hTail) hIndex J hAxes hG.1.symm j

end QSampVerif.HNTest.NativeLabel
