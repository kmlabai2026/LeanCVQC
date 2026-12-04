import Theorems.Lem_QSampVerif_NativeSourceMarkedCounterAgreement
import Theorems.Lem_QSampVerif_NativeSourceMarkedIndexedSides
import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkedMass
import Theorems.Lem_QSampVerif_SourceMarkedExpectedSide

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity SourceMarkNativeTicket
open scoped Classical

variable {S : QFHEScheme} {κ L bits : ℕ}

/-- At the physical end of the run, take the original retained windows
with the exact stopped marked substitution at each reached position. -/
theorem nativeSourceIndexedStoppedSide_eq_window
    (P : Prover) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (tape : RSPMarkedTape modes.length)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (right : Bool) (A : Finset (Fin modes.length)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i)) :
    let windows := rspSourceKeepWindows (rspIndexedChoice C₀ modes.length d coins) modes.length N
    let request := fun i (_ : List NativeSourcePublicRecord) => rspIndexedRequest C₀ d modes coins i
    ∀ hFull : windows.before.length = modes.length,
      nativeSourceIndexedMarkedSide P C₀ d modes coins tape anchor decode choose ψ right N =
        (⟨windows.before.length,nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ
          (nativeStoppedMarkedMode A family ∘ Fin.cast hFull) right⟩ : Σ k, NativeSourceKetHistory P.n k) := by
  intro windows request hFull
  apply nativeSourceIndexedMarkedSide_eq_windows
  intro i
  let j := Fin.cast hFull i
  change markedSidePolicyMode (tape.substitution d j.val) = some (nativeStoppedMarkedMode A family j)
  rw [nativeStoppedMarkedMode_eq_static A hA family tape hMark hFamily j]
  cases nativeStoppedMarkedMode A family j with
  | inl b => cases b <;> rfl
  | inr f => rfl

/-- When the original score and shortage checks pass, the terminal
weighted counter readout uses precisely the selected-family count in
the stopped expansion. Every aborting or original rejecting branch
contributes zero. -/
theorem nativeSourceStoppedCounter_payoff
    (decode : RSPFirstDecoder) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (reply : ℕ → Str × Str) (tape : RSPMarkedTape modes.length)
    (bad expectedBad : ℕ → Bool) (right : Bool) (s : ℝ)
    (A : Finset (Fin modes.length)) (hA : A.card = d) (family : ↥A → SourceDefectFamily)
    (hMark : ∀ i, tape.marks i = decide (i ∈ A))
    (hFamily : ∀ i : ↥A, tape.families i.val = some (family i))
    (hSide : ∀ i < N, ∀ f : SourceDefectFamily,
      rspIndexedChoice C₀ modes.length d coins i = true →
      rspIndexedMarkedKept C₀ modes.length d coins i < modes.length →
      tape.substitution d (rspIndexedMarkedKept C₀ modes.length d coins i) = .paired f →
      expectedBad i = expectedBadSide right (some f)) :
    let C := rspIndexedMarkedCounters decode C₀ d modes coins reply tape bad expectedBad N
    let log := rspIndexedLog decode C₀ d modes coins reply N
    let accept := !C.aborted && rspAttemptChecks C₀ d modes.length log
    (if accept then Real.exp (s*C.failures.val) else 0) =
      if accept then Real.exp (s * nativeMarkedFamilyFailures A family right) else 0 := by
  intro C log accept
  by_cases hPass : accept = true
  · rw [if_pos hPass,if_pos hPass]
    have hAccept : (!C.aborted && rspAttemptChecks C₀ d modes.length log) = true := hPass
    have hLive : C.aborted = false := by
      have h := (Bool.and_eq_true_iff.mp hAccept).1
      simpa using h
    have hChecked := (Bool.and_eq_true_iff.mp hAccept).2
    have hEnough : modes.length ≤ log.retained.length := by
      simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at hChecked
      exact hChecked.1
    have hRank : rspIndexedMarkedKept C₀ modes.length d coins N = modes.length := by
      have hLen : rspIndexedMarkedKept C₀ modes.length d coins N = log.retained.length := by
        simp only [log,rspIndexedLog,List.length_reverse,List.length_map,rspIndexedMarkedKept]
      have hBound : rspIndexedMarkedKept C₀ modes.length d coins N ≤ modes.length := by
        simp only [rspIndexedMarkedKept,rspKeptIndices_count,min_le_left]
      omega
    have hf := rspMarkedCounters_failureCount decode C₀ d N modes coins reply tape bad expectedBad
      (fun f => expectedBadSide right (some f)) hLive hSide
    rw [hRank,← Fin.sum_univ_eq_sum_range] at hf
    have hSlot (i : Fin modes.length) :
        (match tape.substitution d i.val with
        | .paired f => (expectedBadSide right (some f)).toNat
        | _ => 0) =
          if h : i ∈ A then (expectedBadSide right (some (family ⟨i,h⟩))).toNat else 0 := by
      rw [nativeStoppedMarkedMode_eq_static A hA family tape hMark hFamily i]
      by_cases hi : i ∈ A
      · have he : nativeStoppedMarkedMode A family i = .inr (family ⟨i,hi⟩) := dif_pos hi
        rw [he,dif_pos hi]
      · have he : nativeStoppedMarkedMode A family i = .inl (decide (∃ j ∈ A, i < j)) := dif_neg hi
        rw [he,dif_neg hi]
        cases decide (∃ j ∈ A, i < j) <;> rfl
    change C.failures.val = _ at hf
    have hF : C.failures.val = nativeMarkedFamilyFailures A family right := by
      refine hf.trans ?_
      have hSum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin modes.length)) = Finset.univ)
        (fun i _ => hSlot i)
      refine hSum.trans ?_
      rw [← Finset.sum_attach_eq_sum_dite A (fun i => (expectedBadSide right (some (family i))).toNat),
        ← Finset.univ_eq_attach]
      unfold nativeMarkedFamilyFailures
      apply Finset.sum_congr rfl
      intro i _
      cases right
      · cases h : (sourceDefectPair (family i).2).1 <;> simp [expectedBadSide,h]
      · cases h : (sourceDefectPair (family i).2).2 <;> simp [expectedBadSide,h]
    rw [hF]
  · rw [if_neg hPass,if_neg hPass]

end QSampVerif.HNTest.NativeLabel
