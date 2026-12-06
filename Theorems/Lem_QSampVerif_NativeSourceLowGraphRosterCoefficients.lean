import Theorems.Lem_QSampVerif_NativeSourceLowGraphRosterRequests

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity
open NativeMeasurement NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- At the same original long key, a marked mode profile fixes every
first raw reply guard and the same physical source coefficient.
Unmarked sites use the honest input mode of the actual ranked roster. -/
theorem reticketGraphRoster_guardedCoefficient
    {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (calibration defect : ℕ) (leftModes rightModes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits)
    (hLen : leftModes.length = rightModes.length) (hTail : leftModes.drop m = rightModes.drop m) :
    let K₀ := leftModes.length
    let pick := rspIndexedChoice calibration K₀ defect coins
    let windows := rspSourceKeepWindows pick K₀ N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hGrid : windows.before.length = K) (D : Finset (Fin K))
      (hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hGrid.symm i)).isSome = true),
    let hFit : m ≤ (rspKeptIndices pick K₀ N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K₀ N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K₀ N m hFit
    ∀ (leftKey rightKey : Fin m → MBQCPadWord.Key) (a b : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin K → Bool) (side : Bool) (decoded : Fin m → Bool),
      let marked (j : Fin m) := (family (j.castLE hSlots)).isSome = true
      let mode (table : List RSPComputationMode) (j : Fin m) := decide (table.getD j.val .computational = .computational)
      let left := originalRSPGraphSeedTickets (mode leftModes) leftKey
      let right := originalRSPGraphSeedTickets (mode rightModes) rightKey
      let guard (ticket : Fin m → (Qubits 2 × Bool) × Qubits 4) :=
        ∀ j, marked j → (ticket j).1.2 = decoded j
      let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
      let fill (table : List RSPComputationMode) (q : Fin m → (Qubits 2 × Bool) × Qubits 4)
          (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
        path.withFreshLabels (rspIndexedRequest calibration defect table (originalGraphReticketCoins site q coins)) fresh
      let op (p : NativeSourceLowFixedPath P S κ L windows family) :=
        nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hGrid.symm i) side).ideal)
          D I (fun i => (p.retained (Fin.cast hGrid.symm i) side).marked) copied
          (cast (congrArg (Density P.n) hGrid) p.trailing.2)
      (∀ j, marked j → leftModes.getD j.val .computational = rightModes.getD j.val .computational) →
      (∀ j, marked j → leftKey j = rightKey j) →
      (guard left ↔ guard right) ∧
      (if guard left then op (fill leftModes left a) else 0) =
        (if guard right then op (fill rightModes right b) else 0) := by
  intro K₀ pick windows family path hSlots K hGrid D hD hFit site leftKey rightKey a b copied side decoded
    marked mode left right guard I fill op hMode hKey
  have hPair (j : Fin m) (hj : marked j) :=
    originalRSPGraphSeedTickets_modeKey leftModes rightModes leftKey rightKey j (hMode j hj) (hKey j hj)
  have hReplies (j : Fin m) (hj : marked j) : (left j).1.2 = (right j).1.2 := congrArg (fun q : Axis × Bool => q.2) (hPair j hj)
  have hGuard : guard left ↔ guard right :=
    ⟨fun h j hj => (hReplies j hj).symm.trans (h j hj),fun h j hj => (hReplies j hj).trans (h j hj)⟩
  refine ⟨hGuard,?_⟩
  by_cases h : guard left
  · rw [if_pos h,if_pos (hGuard.mp h)]
    exact reticketGraphRoster_orientationPathOperator P calibration defect leftModes rightModes coins hLen hTail
      path hSlots hGrid D hD left right a b copied side (fun j hj => congrArg (fun q : Axis × Bool => q.1) (hPair j hj))
  · rw [if_neg h,if_neg (fun g => h (hGuard.mpr g))]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
