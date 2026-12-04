import Theorems.Lem_QSampVerif_NativeSourceLowRetainedLabels
import Theorems.Lem_QSampVerif_NativeSourceRawTestOpenings
import Theorems.Lem_QSampVerif_NativeSourceCanonicalSlotPolicy

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

/-- One complete original low-order source path with all independent
raw replies and the fixed attempt schedule. The native windows at
retained ranks carry the actual growing physical workspace. -/
structure NativeSourceLowFixedPath (P : Prover) (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (family : Fin windows.before.length → Option SourceDefectFamily) where
  request : ℕ → RSPAttemptRequest
  decode : RSPFirstDecoder
  anchor : ℕ → Fin 9
  reference : Question 9
  raw : ∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)
  tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after

namespace NativeSourceLowFixedPath

variable {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
variable {family : Fin windows.before.length → Option SourceDefectFamily}

noncomputable def windowBranch (p : NativeSourceLowFixedPath P S κ L windows family)
    (i : Fin windows.before.length) (right : Bool)
    (raw : NativeSourceLowActiveWindowRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      p.reference (windows.before.get i).1 (family i)) (history : List NativeSourcePublicRecord) :
    NativeSourceLowKeptBranch S κ L (nativeOriginalRetainedStep P windows false i.val) :=
  nativeSourceLowWindowBranch P S κ L i.val (nativeOriginalRetainedStep P windows false i.val)
    (nativeOriginalRetainedStep P windows true i.val) p.decode (fun j _ => p.request j) p.anchor p.reference
    (nativeSourceWindowKeptAxes windows p.request) (family i) right (windows.before.get i).1 history
    (nativeSourceLowActiveWindowRaw_toRaw (P := P) raw)

noncomputable def history (p : NativeSourceLowFixedPath P S κ L windows family) : ℕ → List NativeSourcePublicRecord :=
  nativeSourceRecordedHistory (fun i raw h => (p.windowBranch i false raw h).record) p.raw []

noncomputable def retained (p : NativeSourceLowFixedPath P S κ L windows family) (i : Fin windows.before.length) (right : Bool) :
    NativeSourceLowKeptBranch S κ L (nativeOriginalRetainedStep P windows false i.val) :=
  p.windowBranch i right (p.raw i) (p.history i.val)

theorem retained_eq_window (p : NativeSourceLowFixedPath P S κ L windows family) (i : Fin windows.before.length) (right : Bool) :
    p.retained i right = nativeSourceLowWindowBranch P S κ L i.val (nativeOriginalRetainedStep P windows false i.val)
      (nativeOriginalRetainedStep P windows true i.val) p.decode (fun j _ => p.request j) p.anchor p.reference
      (fun j _ => nativeSourceWindowKeptAxes windows p.request j []) (family i) right (windows.before.get i).1 (p.history i.val)
      (nativeSourceLowActiveWindowRaw_toRaw (P := P) (p.raw i)) := rfl

private theorem keptBranch_record_side {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (anchor : Fin 9)
    (family : Option SourceDefectFamily) (history : List NativeSourcePublicRecord)
    (before : Matrix (Qubits n) (Qubits n) ℂ)
    (raw : NativeSourceLowActiveKeptRaw S κ L first next choice.reference family) (right : Bool) :
    (nativeSourceLowKeptBranch S κ L first next choice anchor family right history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)).record =
    (nativeSourceLowKeptBranch S κ L first next choice anchor family false history before
      (nativeSourceLowActiveKeptRaw_toRaw family raw)).record := by
  cases family with
  | none =>
    obtain ⟨v,r,s⟩ := raw
    rfl
  | some f =>
    obtain ⟨r,s⟩ := raw
    rfl

theorem windowBranch_record_side (p : NativeSourceLowFixedPath P S κ L windows family)
    (i : Fin windows.before.length) (right : Bool)
    (raw : NativeSourceLowActiveWindowRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      p.reference (windows.before.get i).1 (family i)) (history : List NativeSourcePublicRecord) :
    (p.windowBranch i right raw history).record = (p.windowBranch i false raw history).record := by
  let k := i.val
  let before := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k p.decode (fun j _ => p.request j))
    (windows.before.get i).1 history raw.1
  let c := nativeWindowChoice p.reference p.decode p.anchor (nativeSourceWindowKeptAxes windows p.request) k before.1
  exact keptBranch_record_side S κ L _ _ c (p.anchor k) (family i) before.1 before.2 raw.2 right

noncomputable def trailing (p : NativeSourceLowFixedPath P S κ L windows family) :=
  nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L windows.before.length p.decode (fun j _ => p.request j))
    windows.after (p.history windows.before.length) p.tail

noncomputable def log (p : NativeSourceLowFixedPath P S κ L windows family) (K : ℕ) : RSPAttemptLog :=
  nativeSourceGroupedLog K p.request p.trailing.1

theorem shape (p : NativeSourceLowFixedPath P S κ L windows family) :
    p.history windows.before.length <+: p.trailing.1 ∧ p.trailing.1.length = windows.flatten.length :=
  nativeSourceLowHistory_shape P S κ L windows p.decode (fun j _ => p.request j) p.anchor p.reference
    (nativeSourceWindowKeptAxes windows p.request) family false p.raw p.tail

theorem retainedRow (p : NativeSourceLowFixedPath P S κ L windows family) {r attempts : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) (hOrder : windows.flatten = List.range attempts)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) attempts)
    (hKeep : r*r ≤ (p.log (r*r)).retained.length) (v : RSPTagVertex r) :
    let i := Fin.cast hLen.symm (rspTagVertexOrder r v)
    let clock := (windows.before.get i).2
    keptAtTagVertex r (p.log (r*r)) hKeep v =
      ⟨clock,sourceRequestAxes (p.request clock),nativeSourceLowActiveKeptLabel (family i) (p.raw i).2⟩ := by
  have hSize : p.trailing.1.length = attempts := by rw [p.shape.2,hOrder,List.length_range]
  exact nativeSourceLowHistory_keptAtTagVertex P S κ L windows hLen attempts hOrder p.decode p.request
    p.anchor p.reference (fun i => nativeSourceWindowKeptAxes windows p.request i []) family false
    (nativeOriginalRetainedStep P windows false) (nativeOriginalRetainedStep P windows true)
    p.raw p.trailing.1 (by rw [hSize]; exact hWindows) hKeep v p.shape.1

def openings (p : NativeSourceLowFixedPath P S κ L windows family) : List (Option (NativeSourceRawOpening S κ L)) :=
  (List.finRange windows.before.length).flatMap (fun i =>
    nativeSourceRawWindow_openingCells P S κ L i.val (windows.before.get i).1 (p.raw i).1 ++ [none]) ++
    nativeSourceRawWindow_openingCells P S κ L windows.before.length windows.after p.tail

theorem openedRows (p : NativeSourceLowFixedPath P S κ L windows family)
    (hPrepares : ∀ i : Fin windows.before.length, sourceRequestPrepares p.request (windows.before.get i).2 = true) :
    ∃ rows : List (NativeSourceOpenedRow S κ L), rows.map NativeSourceOpenedRow.clock = windows.flatten ∧
      rows.map NativeSourceOpenedRow.record = p.trailing.1 ∧ (∀ row ∈ rows, row.valid p.decode p.request) ∧
      rows.map NativeSourceOpenedRow.opening = p.openings :=
  nativeSourceLowHistory_openedRows P S κ L windows p.decode p.request p.anchor p.reference
    (fun i => nativeSourceWindowKeptAxes windows p.request i []) family false hPrepares p.raw p.tail

theorem retained_length (p : NativeSourceLowFixedPath P S κ L windows family) (K attempts : ℕ)
    (hOrder : windows.flatten = List.range attempts)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) K attempts) :
    (p.log K).retained.length = windows.before.length := by
  have hSize : p.trailing.1.length = attempts := by rw [p.shape.2,hOrder,List.length_range]
  unfold log
  rw [nativeSourceGroupedLog_eq_protected,hSize]
  simp only [nativeSourceProtectedLog,List.length_reverse,List.length_map,← hWindows]

end NativeSourceLowFixedPath

end QSampVerif.HNTest.NativeLabel
