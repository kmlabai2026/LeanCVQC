import Theorems.Lem_QSampVerif_NativeSourceLowGraphRosterCoefficients
import Theorems.Lem_QSampVerif_ProtocolOriginalMarkedModeProfile

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- The canonical first-reply guard and the actual oriented source
coefficient agree at every long key on the original marked mode
profile. The same original Kraus coordinate and retired source word
are read on both rosters. -/
theorem originalRankedModeProfile_guardedCoefficient {S : QFHEScheme} {κ L bits N m r : ℕ} [NeZero r]
    (P : Prover) (calibration defect : ℕ) (left right : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (hLen : left.length = right.length)
    (hTail : left.drop m = right.drop m) :
    let pick := rspIndexedChoice calibration left.length defect coins
    let windows := rspSourceKeepWindows pick left.length N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      (hFull : windows.before.length = r*r) (D : Finset (Fin (r*r)))
      (_hD : ∀ i : Fin (r*r), i ∈ D ↔ (family (Fin.cast hFull.symm i)).isSome = true)
      (_hProfile : originalGraphMarkedModeProfile D left = originalGraphMarkedModeProfile D right),
    let hFit : m ≤ (rspKeptIndices pick left.length N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick left.length N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick left.length N m hFit
    ∀ (key : Fin m → MBQCPadWord.Key) (decoded : Fin m → Bool)
      (freshL freshR : ∀ i, NativeSourceLowFreshLabel (family i)) (copied : Fin (r*r) → Bool) (side : Bool),
    let mode (book : List RSPComputationMode) (j : Fin m) := decide (book.getD j.val .computational = .computational)
    let active (j : Fin m) := (family (j.castLE hSlots)).isSome = true
    let ticket (book : List RSPComputationMode) := originalRSPGraphSeedTickets (mode book) key
    let guard (book : List RSPComputationMode) := ∀ j, active j → (ticket book j).1.2 = decoded j
    let fill (book : List RSPComputationMode) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      path.withFreshLabels (rspIndexedRequest calibration defect book (originalGraphReticketCoins site (ticket book) coins)) fresh
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let op (p : NativeSourceLowFixedPath P S κ L windows family) :=
      nativeSourceOrientationPathOperator (fun i => (p.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (p.retained (Fin.cast hFull.symm i) side).marked) copied (cast (congrArg (Density P.n) hFull) p.trailing.2)
    (guard left ↔ guard right) ∧
    ∀ z, (if guard left then (op (fill left freshL) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r) else 0) =
      (if guard right then (op (fill right freshR) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r) else 0) := by
  intro pick windows family path hSlots hFull D hD hProfile hFit site key decoded freshL freshR copied side
    mode active ticket guard fill I op
  have hMode (j : Fin m) (hj : active j) : left.getD j.val .computational = right.getD j.val .computational := by
    let i := Fin.cast hFull (j.castLE hSlots)
    have hIndex : Fin.cast hFull.symm i = j.castLE hSlots := Fin.ext rfl
    have hi : i ∈ D := (hD i).mpr (hIndex.symm ▸ hj)
    exact originalGraphMarkedModeProfile_mode_eq D left right hProfile i hi
  have hCoeff := reticketGraphRoster_guardedCoefficient (N := N) (m := m) P calibration defect left right coins hLen hTail
    path hSlots hFull D hD key key freshL freshR copied side decoded hMode (fun _ _ => rfl)
  refine ⟨hCoeff.1,?_⟩
  intro z
  have h := congrFun hCoeff.2 z
  by_cases hGuard : guard left
  · have hRight := hCoeff.1.mp hGuard
    change (if guard left then op (fill left freshL) else 0) z = (if guard right then op (fill right freshR) else 0) z at h
    rw [if_pos hGuard,if_pos hRight] at h
    exact (if_pos hGuard).trans ((congrArg (fun U => U.submatrix id (nativeSourceMajorityOperatorBasis P.n r)) h).trans (if_pos hRight).symm)
  · have hRight : ¬ guard right := fun hr => hGuard (hCoeff.1.mpr hr)
    rw [if_neg hGuard,if_neg hRight]

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
