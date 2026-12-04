import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_RSPTagPhysicalHistory
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

/-- Fixing the original attempt schedule fixes the exact public Bell
question, for every array of protected retained preparation labels. -/
theorem nativeSourceProtectedLog_bellQuestion (K N r : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Qubits 9) :
    rspVerifierTagMessage r (nativeSourceProtectedLog K N request label) =
      tup [unary r, tup ((rspKeptIndices (sourceRequestPrepares request) K N).map unary)] := by
  simp only [rspVerifierTagMessage, nativeSourceProtectedLog, List.reverse_reverse,
    List.map_map, Function.comp_def]

/-- Changing the fresh private preparation labels leaves the earlier
score test exactly unchanged, with the original protected test bits. -/
theorem nativeSourceProtectedLog_sameScore (C₀ d K N : ℕ) (request : ℕ → RSPAttemptRequest)
    (left right : ℕ → Qubits 9)
    (hTest : ∀ i ∈ (List.range N).filter (fun i => !(sourceRequestPrepares request i)), left i 0 = right i 0) :
    rspAttemptChecks C₀ d K (nativeSourceProtectedLog K N request left) =
      rspAttemptChecks C₀ d K (nativeSourceProtectedLog K N request right) := by
  have hBits := List.map_congr_left hTest
  have hWin : (nativeSourceProtectedLog K N request left).wins =
      (nativeSourceProtectedLog K N request right).wins := congrArg (fun bits => bits.count true) hBits
  simp only [rspAttemptChecks, hWin]
  simp only [nativeSourceProtectedLog, List.length_reverse, List.length_map]

/-- The literal Bell test looks up the chosen ideal tag at the original
chronological retained attempt and physical port, including the nine-qubit
bank's computation-coordinate offset. -/
theorem nativeSourceProtectedLog_tagAt (K N r : ℕ) (request : ℕ → RSPAttemptRequest)
    (label : ℕ → Qubits 9) (p : RSPTagVertex r × Fin 8) (i : ℕ)
    (hAt : (rspKeptIndices (sourceRequestPrepares request) K N)[p.1.1.val*r+p.1.2.val]? = some i) :
    rspTagPrivateLabel r (nativeSourceProtectedLog K N request label) p =
      (sourceRequestAxes (request i) p.2.succ, label i p.2.succ) := by
  simp only [rspTagPrivateLabel, nativeSourceProtectedLog, List.reverse_reverse, List.getElem?_map, hAt, Option.map_some]

/-- The kept source attempt at the original graph vertex's row-major address. -/
def nativeSourceTagVertexAttempt (K N r : ℕ) [NeZero r] (request : ℕ → RSPAttemptRequest)
    (hKeep : r*r ≤ (rspKeptIndices (sourceRequestPrepares request) K N).length) (v : RSPTagVertex r) : ℕ :=
  (rspKeptIndices (sourceRequestPrepares request) K N)[(rspTagVertexOrder r v).val]'(
    (rspTagVertexOrder r v).isLt.trans_le hKeep)

theorem nativeSourceProtectedLog_tagAt_vertex (K N r : ℕ) [NeZero r] (request : ℕ → RSPAttemptRequest)
    (hKeep : r*r ≤ (rspKeptIndices (sourceRequestPrepares request) K N).length)
    (label : ℕ → Qubits 9) (p : RSPTagVertex r × Fin 8) :
    let i := nativeSourceTagVertexAttempt K N r request hKeep p.1
    rspTagPrivateLabel r (nativeSourceProtectedLog K N request label) p =
      (sourceRequestAxes (request i) p.2.succ, label i p.2.succ) := by
  intro i
  apply nativeSourceProtectedLog_tagAt
  rw [← rspTagVertexOrder_index]
  exact List.getElem?_eq_getElem ((rspTagVertexOrder r p.1).isLt.trans_le hKeep)

/-- Arbitrary variations of the original private tags leave the exact
Bell question, source score, and chronological computation labels fixed
when the same kept attempts, test results, and computation sites are used. -/
theorem nativeSourceProtectedLog_sameBellScoreAndComputation (C₀ d K N r : ℕ)
    (left right : ℕ → RSPAttemptRequest) (u w : ℕ → Qubits 9)
    (hPrep : sourceRequestPrepares left = sourceRequestPrepares right)
    (hTest : ∀ i ∈ (List.range N).filter (fun i => !(sourceRequestPrepares right i)), u i 0 = w i 0)
    (hComp : ∀ i ∈ rspKeptIndices (sourceRequestPrepares right) K N,
      sourceRequestAxes (left i) 0 = sourceRequestAxes (right i) 0 ∧ u i 0 = w i 0) :
    let L := nativeSourceProtectedLog K N left u
    let R := nativeSourceProtectedLog K N right w
    rspVerifierTagMessage r L = rspVerifierTagMessage r R ∧ rspAttemptChecks C₀ d K L = rspAttemptChecks C₀ d K R ∧
      L.retained.reverse.map rspComputationLabel = R.retained.reverse.map rspComputationLabel := by
  intro L R
  have hBell : rspVerifierTagMessage r L = rspVerifierTagMessage r R := by
    simp only [L, R, nativeSourceProtectedLog_bellQuestion, hPrep]
  have hScore : rspAttemptChecks C₀ d K L = rspAttemptChecks C₀ d K R := by
    have hLeft : rspAttemptChecks C₀ d K L = rspAttemptChecks C₀ d K (nativeSourceProtectedLog K N right u) := by
      simp only [L, rspAttemptChecks, nativeSourceProtectedLog, List.length_reverse, List.length_map]
      change (decide (K ≤ (rspKeptIndices (sourceRequestPrepares left) K N).length) &&
        rspScoreAccepted C₀ K d ((List.range N).filter (fun i => !(sourceRequestPrepares left i))).length
          ((((List.range N).filter (fun i => !(sourceRequestPrepares left i))).map (fun i => u i 0)).count true)) = _
      rw [hPrep]
      rfl
    exact hLeft.trans (nativeSourceProtectedLog_sameScore C₀ d K N right u w hTest)
  refine ⟨hBell, hScore, ?_⟩
  simp only [L, R, nativeSourceProtectedLog, List.reverse_reverse, List.map_map, hPrep]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hAxis,hBit⟩ := hComp i hi
  simp only [Function.comp_def, rspComputationLabel, hAxis, hBit]

end QSampVerif.HNTest.NativeLabel
