import Theorems.Lem_QSampVerif_NativeSourceLowWindowBranches

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The actual unretained window uses only its own request positions.
Changing a private preparation on a different attempt leaves every
intervening raw record map exactly the same. -/
theorem nativeSourceOriginalRawWindowPath_sameRequests (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (decode : RSPFirstDecoder) (left right : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (raw : NativeSourceRawWindow (fun i => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)) window)
    (hReq : ∀ i ∈ window, ∀ h, left i h = right i h) :
    nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode left) window history raw =
      nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode right) window history raw := by
  induction window generalizing history with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨u,v⟩ := raw
    let X := nativeSourceOriginalRawWindowStep P S κ L k decode left
    let Y := nativeSourceOriginalRawWindowStep P S κ L k decode right
    have hStep : X i history u = Y i history u := by
      unfold X Y nativeSourceOriginalRawWindowStep
      rw [hReq i List.mem_cons_self history]
    change ((nativeSourceRawWindowPath X rest (X i history u).1 v).1,
        (nativeSourceRawWindowPath X rest (X i history u).1 v).2 * (X i history u).2) =
      ((nativeSourceRawWindowPath Y rest (Y i history u).1 v).1,
        (nativeSourceRawWindowPath Y rest (Y i history u).1 v).2 * (Y i history u).2)
    rw [hStep,ih (Y i history u).1 v (fun j hj => hReq j (List.mem_cons_of_mem _ hj))]

end QSampVerif.HNTest.NativeLabel
