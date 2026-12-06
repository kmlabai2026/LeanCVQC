import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketCell

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical

/-- Refilling the first graph tickets preserves the full retained
prefix for every ticket word. The exact keep schedule depends only on
the original keep and test coins. -/
theorem graphTickets_retained_length {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (calibration defect : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (K : ℕ) (hK : K = modes.length) :
    let pick := rspIndexedChoice calibration modes.length defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlot : m ≤ windows.before.length),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    ∀ (tickets : Fin m → (Qubits 2 × Bool) × Qubits 4)
      (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
    let request := rspIndexedRequest calibration defect modes (originalGraphReticketCoins site tickets coins)
    ((path.withFreshLabels request fresh).log K).retained.length = windows.before.length := by
  subst K
  intro pick windows family path hSlot hFit site tickets fresh request
  let replay := path.withFreshLabels request fresh
  have hPrepare : sourceRequestPrepares replay.request = pick :=
    nativeSourceIndexedRequest_prepares calibration defect modes (originalGraphReticketCoins site tickets coins)
  have hWindow := rspSourceKeepWindows_spec pick modes.length N
  apply replay.retained_length modes.length N hWindow.2
  rw [hPrepare]
  exact hWindow.1

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
