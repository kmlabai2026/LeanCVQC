import Theorems.Lem_QSampVerif_NativeSourceLowHistoryLabels
import Theorems.Lem_QSampVerif_NativeSourceLowSignedWindows

set_option autoImplicit false
set_option maxRecDepth 10100
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The raw chronology of a low-order source term keeps the complete
record and appends the original trailing window in place. -/
theorem nativeSourceLowHistory_shape (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (anchor : ℕ → Fin 9) (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (family : Fin windows.before.length → Option SourceDefectFamily) (right : Bool) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val)
      reference (windows.before.get i).1 (family i)
    let T (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P N i false)
      (nativeOriginalSourceStep P N i true)
    let W (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :=
      nativeSourceLowWindowBranch P S κ L i.val (first i.val) (next i.val) decode request anchor reference axes
        (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) u)
    ∀ (raw : ∀ i, R i) (tail : NativeSourceRawWindow T windows.after),
    let history := nativeSourceRecordedHistory (fun i u h => (W i u h).record) raw []
    let out := (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L N decode request)
      windows.after (history N) tail).1
    history N <+: out ∧ out.length = windows.flatten.length := by
  intro N first next R T W raw tail history out
  let before (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :=
    (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L i.val decode request)
      (windows.before.get i).1 h u.1).1
  have hPrefix (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) : h <+: before i u h :=
    nativeSourceOriginalRawWindowPath_preservesPrefix P S κ L i.val decode request (windows.before.get i).1 h u.1
  have hLength (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :
      (before i u h).length = h.length+(windows.before.get i).1.length :=
    nativeSourceOriginalRawWindowPath_length P S κ L i.val decode request (windows.before.get i).1 h u.1
  have hRow (i : Fin N) (u : R i) (h : List NativeSourcePublicRecord) :
      ∃ row : NativeSourcePublicRecord, (W i u h).record = before i u h ++ [row] ∧ True := by
    have hActive : (W i u h).active = true :=
      nativeSourceLowActiveWindowBranch_active P S κ L i.val (first i.val) (next i.val) decode request anchor reference axes
        (family i) right (windows.before.get i).1 h u
    obtain ⟨row,he,_,_⟩ := nativeSourceLowWindowBranch_record P S κ L i.val (first i.val) (next i.val) decode request anchor
      reference axes (family i) right (windows.before.get i).1 h (nativeSourceLowActiveWindowRaw_toRaw (P := P) u) hActive
    exact ⟨row,he,True.intro⟩
  have hStart : (history N).length = (windows.before.flatMap (fun w => w.1++[w.2])).length := by
    by_cases hN : N = 0
    · have hEmpty : windows.before = [] := List.length_eq_zero_iff.mp hN
      rw [congrArg (fun i => (history i).length) hN,hEmpty]
      rfl
    · let i : Fin N := ⟨0,Nat.pos_of_ne_zero hN⟩
      exact (nativeSourceRecordedHistory_windowShape windows before (fun i u h => (W i u h).record)
        (fun _ _ _ _ => True) hPrefix hLength hRow raw i).1
  refine ⟨nativeSourceOriginalRawWindowPath_preservesPrefix P S κ L N decode request windows.after (history N) tail,?_⟩
  change (nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L N decode request)
    windows.after (history N) tail).1.length = _
  rw [nativeSourceOriginalRawWindowPath_length,hStart,RSPKeepWindows.flatten,List.length_append]

end QSampVerif.HNTest.NativeLabel
