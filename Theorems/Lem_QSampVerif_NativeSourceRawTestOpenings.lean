import Theorems.Lem_QSampVerif_NativeSourceLowHistoryShape
import Theorems.Lem_QSampVerif_NativeSourceTerminalReadout

set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical

/-- The exact encryption coins and two raw replies that open an
original unretained attempt. -/
abbrev NativeSourceRawOpening (S : QFHEScheme) (κ L : ℕ) := RSPAttemptCipherCoins S κ L × (Str × Str)

structure NativeSourceOpenedRow (S : QFHEScheme) (κ L : ℕ) where
  clock : ℕ
  record : NativeSourcePublicRecord
  opening : Option (NativeSourceRawOpening S κ L)

/-- The branch's protected test bit is computed from the exact
first ciphertext and two raw reports recorded at its original clock. -/
def NativeSourceOpenedRow.valid {S : QFHEScheme} {κ L : ℕ}
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) (row : NativeSourceOpenedRow S κ L) : Prop :=
  match request row.clock with
  | .prepare _ => True
  | .test trial => ∃ o, row.opening = some o ∧ row.record.2.2 0 = trial.acceptsReport
      (rspAttemptDecode decode (.test trial) (rspAttemptCoinsFromSections (default : RSPAttemptSetupCoins 0) o.1) o.2.1) o.2.2

private def openedUnretainedRow {S : QFHEScheme} {κ L n : ℕ} (first next : RoundStep n)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) (i : ℕ)
    (raw : NativeUnretainedAttemptRecord S κ L first next) : NativeSourceOpenedRow S κ L :=
  ⟨i,nativeUnretainedPublicRecord S κ L first next decode (request i) raw,
    some ((raw.1.1,raw.1.2.1),(List.ofFn raw.1.2.2,List.ofFn raw.2))⟩

private theorem openedUnretainedRow_valid {S : QFHEScheme} {κ L n : ℕ} (first next : RoundStep n)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) (i : ℕ)
    (raw : NativeUnretainedAttemptRecord S κ L first next) :
    (openedUnretainedRow first next decode request i raw).valid decode request := by
  unfold NativeSourceOpenedRow.valid
  change (match request i with | .prepare _ => True | .test _ => _)
  cases h : request i with
  | prepare axes => trivial
  | test trial =>
    refine ⟨_,rfl,?_⟩
    simp only [openedUnretainedRow,nativeUnretainedPublicRecord,h,Fin.val_zero,decide_true,Bool.true_and,
      compiledCHSHFirstLabel,rspAttemptDecode,rspAttemptCoinsFromSections,rspAttemptFirstPacket]

/-- The raw openings in a complete intervening window preserve its
exact chronological indices and the verifier's protected records. -/
def nativeSourceRawWindow_openedRows (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) :
    (window : List ℕ) → NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true)) window → List (NativeSourceOpenedRow S κ L)
  | [], _ => []
  | i::is, raw => openedUnretainedRow (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)
      decode request i raw.1 :: nativeSourceRawWindow_openedRows P S κ L k decode request is raw.2

/-- Test openings use only the original raw responses and ciphertext
coins. This word is independent of the readout and of all preparation
labels. -/
def nativeSourceRawWindow_openingCells (P : Prover) (S : QFHEScheme) (κ L k : ℕ) :
    (window : List ℕ) → NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true)) window → List (Option (NativeSourceRawOpening S κ L))
  | [], _ => []
  | _::is, raw => some ((raw.1.1.1,raw.1.1.2.1),(List.ofFn raw.1.1.2.2,List.ofFn raw.1.2)) ::
      nativeSourceRawWindow_openingCells P S κ L k is raw.2

theorem nativeSourceRawWindow_openedRows_opening (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) (window : List ℕ)
    (raw : NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true)) window) :
    (nativeSourceRawWindow_openedRows P S κ L k decode request window raw).map NativeSourceOpenedRow.opening =
      nativeSourceRawWindow_openingCells P S κ L k window raw := by
  induction window with
  | nil => rfl
  | cons i rest ih =>
    simp only [nativeSourceRawWindow_openedRows,nativeSourceRawWindow_openingCells,List.map_cons,ih,openedUnretainedRow]

theorem nativeSourceRawWindow_openedRows_spec (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest) (window : List ℕ)
    (raw : NativeSourceRawWindow
      (fun i => NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true)) window) (history : List NativeSourcePublicRecord) :
    let rows := nativeSourceRawWindow_openedRows P S κ L k decode request window raw
    rows.map NativeSourceOpenedRow.clock = window ∧ (∀ row ∈ rows, row.valid decode request) ∧
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode (fun j _ => request j))
      window history raw).1 = history ++ rows.map NativeSourceOpenedRow.record := by
  induction window generalizing history with
  | nil => exact ⟨rfl,by simp [nativeSourceRawWindow_openedRows],by simp [nativeSourceRawWindowPath,nativeSourceRawWindow_openedRows]⟩
  | cons i is ih =>
    obtain ⟨r,u⟩ := raw
    let o := openedUnretainedRow (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true) decode request i r
    let rows := nativeSourceRawWindow_openedRows P S κ L k decode request is u
    have hTail := ih u (history++[o.record])
    change (o::rows).map NativeSourceOpenedRow.clock = i::is ∧ (∀ row ∈ o::rows, row.valid decode request) ∧ _
    refine ⟨congrArg (List.cons i) hTail.1,?_,?_⟩
    · intro row hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact openedUnretainedRow_valid ..
      · exact hTail.2.1 row hr
    · change (nativeSourceRawWindowPath _ is (history++[o.record]) u).1 = history ++ (o.record::rows.map NativeSourceOpenedRow.record)
      rw [hTail.2.2,List.append_assoc,List.singleton_append]

/-- The complete low-order chronology carries the actual raw openings
of every test, including the trailing attempts after the retained bank
is full. The reconstructed retained labels stay in the same positions. -/
theorem nativeSourceLowHistory_openedRows (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder) (request : ℕ → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (family : Fin windows.before.length → Option SourceDefectFamily) (right : Bool)
    (hPrepares : ∀ i : Fin windows.before.length, sourceRequestPrepares request (windows.before.get i).2 = true) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false)
      (nativeOriginalSourceStep P N i true)
    let W (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (next i.val) decode (fun j _ => request j)
        anchor reference (fun j _ => axes j) (family i) right (windows.before.get i).1 h
        (nativeSourceLowActiveWindowRaw_toRaw (P := P) u)
    ∀ (raw : ∀ i, R i) (tail : NativeSourceRawWindow T windows.after),
    let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
    let out := (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L N decode (fun j _ => request j))
      windows.after (history N) tail).1
    ∃ rows : List (NativeSourceOpenedRow S κ L),
      rows.map NativeSourceOpenedRow.clock = windows.flatten ∧
      rows.map NativeSourceOpenedRow.record = out ∧ (∀ row ∈ rows, row.valid decode request) ∧
      rows.map NativeSourceOpenedRow.opening = (List.finRange N).flatMap (fun i =>
        nativeSourceRawWindow_openingCells P S κ L i.val (windows.before.get i).1 (raw i).1 ++ [none]) ++
        nativeSourceRawWindow_openingCells P S κ L N windows.after tail := by
  intro N first next R T W raw tail history out
  let clocks (j : ℕ) := (windows.before.take j).flatMap (fun w => w.1++[w.2])
  let opened (i : Fin N) := nativeSourceRawWindow_openingCells P S κ L i.val (windows.before.get i).1 (raw i).1 ++ [none]
  have hPrefix (j : ℕ) (hj : j ≤ N) : ∃ rows : List (NativeSourceOpenedRow S κ L),
      rows.map NativeSourceOpenedRow.clock = clocks j ∧ rows.map NativeSourceOpenedRow.record = history j ∧
      (∀ row ∈ rows, row.valid decode request) ∧
      rows.map NativeSourceOpenedRow.opening = ((List.finRange N).take j).flatMap opened := by
    induction j with
    | zero => exact ⟨[],rfl,rfl,(fun _ h => nomatch h),rfl⟩
    | succ j ih =>
      let i : Fin N := ⟨j,hj⟩
      obtain ⟨old,hOldClock,hOldRecord,hOld,hOldOpen⟩ := ih (Nat.le_of_succ_le hj)
      let win := (windows.before.get i).1
      let before := nativeSourceRawWindow_openedRows P S κ L i.val decode request win (raw i).1
      have hBefore := nativeSourceRawWindow_openedRows_spec P S κ L i.val decode request win (raw i).1 (history j)
      let branch := W i (raw i) (history j)
      have hActive : branch.active = true := nativeSourceLowActiveWindowBranch_active P S κ L i.val
        (first i.val) (next i.val) decode (fun m _ => request m) anchor reference (fun m _ => axes m)
        (family i) right win (history j) (raw i)
      obtain ⟨row,hBranch,_,_⟩ := nativeSourceLowWindowBranch_record P S κ L i.val (first i.val) (next i.val) decode
        (fun m _ => request m) anchor reference (fun m _ => axes m) (family i) right win (history j)
        (nativeSourceLowActiveWindowRaw_toRaw (P := P) (raw i)) hActive
      have hRecord : branch.record = (history j ++ before.map NativeSourceOpenedRow.record) ++ [row] :=
        hBranch.trans (congrArg (· ++ [row]) hBefore.2.2)
      have hNext : history (j+1) = branch.record :=
        nativeSourceRecordedHistory_succ (fun i u h => (W i u h).record) raw [] i
      let retained : NativeSourceOpenedRow S κ L := ⟨(windows.before.get i).2,row,none⟩
      have hRetained : retained.valid decode request := by
        unfold NativeSourceOpenedRow.valid
        change (match request (windows.before.get i).2 with | .prepare _ => True | .test _ => _)
        have hs := hPrepares i
        cases hr : request (windows.before.get i).2 with
        | test trial => simp only [sourceRequestPrepares,hr,Bool.false_eq_true] at hs
        | prepare axes => trivial
      refine ⟨(old++before)++[retained],?_,?_,?_,?_⟩
      · rw [List.map_append,List.map_append,hOldClock,hBefore.1]
        change (clocks j ++ win) ++ [(windows.before.get i).2] = clocks (j+1)
        unfold clocks
        rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.flatMap_singleton,List.append_assoc]
        rfl
      · rw [List.map_append,List.map_append,hOldRecord,hNext,hRecord]
        rfl
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (List.mem_append.mp hr).elim (hOld r) (hBefore.2.1 r)
        · rw [List.mem_singleton.mp hr]
          exact hRetained
      · have hFit : j < (List.finRange N).length := by simpa only [List.length_finRange] using i.isLt
        have he := nativeSourceRawWindow_openedRows_opening P S κ L i.val decode request win (raw i).1
        rw [List.map_append,List.map_append,hOldOpen,he,List.take_succ_eq_append_getElem hFit,List.flatMap_append,
          List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getElem_finRange,List.append_assoc]
        rfl
  obtain ⟨rows,hClock,hRecord,hRows,hOpen⟩ := hPrefix N (Nat.le_refl _)
  let followed := nativeSourceRawWindow_openedRows P S κ L N decode request windows.after tail
  have hTail := nativeSourceRawWindow_openedRows_spec P S κ L N decode request windows.after tail (history N)
  refine ⟨rows++followed,?_,?_,?_,?_⟩
  · rw [List.map_append,hClock,hTail.1]
    simp only [clocks,N,List.take_length,RSPKeepWindows.flatten]
  · rw [List.map_append,hRecord]
    exact hTail.2.2.symm
  · intro row hr
    exact (List.mem_append.mp hr).elim (hRows row) (hTail.2.1 row)
  · rw [List.map_append,hOpen,nativeSourceRawWindow_openedRows_opening,
      List.take_of_length_le (by rw [List.length_finRange])]

end QSampVerif.HNTest.NativeLabel
