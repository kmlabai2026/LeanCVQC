import Theorems.Lem_QSampVerif_NativeSourceLowHistoryShape

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 4000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

/-- The private retained label from the actual raw branch. On a marked
call this comes from the original fixed packet. On an ideal call it is
the independent fresh nine-bit word. -/
def nativeSourceLowActiveKeptLabel {n : ℕ} {S : QFHEScheme} {κ L : ℕ}
    {first next : RoundStep n} {reference : Question 9} (family : Option SourceDefectFamily) :
    NativeSourceLowActiveKeptRaw S κ L first next reference family → Qubits 9 :=
  match family with
  | none => fun raw => raw.1
  | some _ => fun raw => raw.1.val.2.2

private theorem nativeSourceLowKeptBranch_keptLabel {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (anchor : Fin 9)
    (family : Option SourceDefectFamily) (right : Bool) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (raw : NativeSourceLowActiveKeptRaw S κ L first next choice.reference family) :
    let q := nativeSourceLowKeptBranch S κ L first next choice anchor family right history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)
    ∃ row, q.record = history++[row] ∧ row.2.2 = nativeSourceLowActiveKeptLabel family raw := by
  cases family with
  | none =>
    obtain ⟨u,r,a⟩ := raw
    exact ⟨_,rfl,rfl⟩
  | some f =>
    obtain ⟨r,a⟩ := raw
    exact ⟨_,rfl,rfl⟩

/-- The actual grouped history records each retained raw label at its
original graph site. This includes the marked records as well as the
fresh pristine labels. -/
theorem nativeSourceLowHistory_keptAtTagVertex {r : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (hLen : windows.before.length = r*r) (attempts : ℕ) (hOrder : windows.flatten = List.range attempts)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (family : Fin windows.before.length → Option SourceDefectFamily) (right : Bool)
    (first next : (k : ℕ) → RoundStep (nativeSourceWidth P.n k))
    (raw : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i))
    (out : List NativeSourcePublicRecord)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares request) (r*r) out.length)
    (hKeep : r*r ≤ (nativeSourceGroupedLog (r*r) request out).retained.length) (v : RSPTagVertex r) :
    let N := windows.before.length
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let W (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (next i.val) decode (fun k _ => request k)
        anchor reference (fun k _ => axes k) (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) u)
    let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
    let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let clock := (windows.before.get i).2
    history N <+: out → keptAtTagVertex r (nativeSourceGroupedLog (r*r) request out) hKeep v =
      ⟨clock,sourceRequestAxes (request clock),nativeSourceLowActiveKeptLabel (family i) (raw i).2⟩ := by
  intro N R W history i clock hTail
  let before (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) :=
    nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k.val decode (fun m _ => request m))
      (windows.before.get k).1 h u.1
  let G (k : Fin N) (u : R k) (_ : List NativeSourcePublicRecord) (row : NativeSourcePublicRecord) :=
    row.2.2 = nativeSourceLowActiveKeptLabel (family k) u.2
  have hPrefix (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) : h <+: (before k u h).1 :=
    nativeSourceOriginalRawWindowPath_preservesPrefix P S κ L k.val decode (fun m _ => request m) (windows.before.get k).1 h u.1
  have hLength (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) : (before k u h).1.length = h.length+(windows.before.get k).1.length :=
    nativeSourceOriginalRawWindowPath_length P S κ L k.val decode (fun m _ => request m) (windows.before.get k).1 h u.1
  have hRecord (k : Fin N) (u : R k) (h : List NativeSourcePublicRecord) :
      ∃ row, (W k u h).record = (before k u h).1 ++ [row] ∧ G k u h row := by
    let c := nativeWindowChoice reference decode anchor (fun k _ => axes k) k.val (before k u h).1
    exact nativeSourceLowKeptBranch_keptLabel S κ L (first k.val) (next k.val) c (anchor k.val)
      (family k) right (before k u h).2 (before k u h).1 u.2
  obtain ⟨_,hPreLen,row,hRow,hRaw⟩ := nativeSourceRecordedHistory_windowShape windows (fun k u h => (before k u h).1)
    (fun k u h => (W k u h).record) G hPrefix hLength hRecord raw i
  have hIndex : (before i (raw i) (history i.val)).1.length = clock :=
    hPreLen.trans (rspKeepWindows_before_index windows attempts hOrder i).symm
  rw [nativeSourceGroupedLog_keptRow_fromPrefix request out windows hLen hWindows hKeep v _ row (hRow.trans hTail) hIndex]
  have hLabel : row.2.2 = nativeSourceLowActiveKeptLabel (family i) (raw i).2 := hRaw
  rw [hLabel]

end QSampVerif.HNTest.NativeLabel
