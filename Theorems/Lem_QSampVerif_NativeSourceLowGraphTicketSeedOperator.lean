import Theorems.Lem_QSampVerif_NativeSourceLowGraphReticketOperators
import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphSeedInverse

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass MBQCPadWord
open scoped Classical Matrix

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- A physical ticket and the canonical inverse of its original long
key produce the same first axis and recorded first reply. -/
theorem originalRSPGraphSeedTickets_sameAxisReply {m : ℕ}
    (mode : Fin m → Bool) (tickets : Fin m → Ticket) (j : Fin m) :
    let key := (nativeSourceComputationKeyTableRegroup mode tickets).1
    let alternate := originalRSPGraphSeedTickets mode key
    let slot := if mode j then RSPComputationMode.computational else .equatorial
    (slot.axis (bitsEquivFin 2 (tickets j).1.1),(tickets j).1.2) =
      (slot.axis (bitsEquivFin 2 (alternate j).1.1),(alternate j).1.2) := by
  intro key alternate slot
  exact (nativeSourceComputationKeyRegroup_axisReply (mode j) (tickets j)).symm.trans
    (originalRSPGraphSeedTickets_axisReply mode key j).symm

/-- At a fixed original raw source record, choosing the canonical
inverse of the actual long graph key preserves either physical
ciphertext arm. The graph pad spare coins may vary. -/
theorem reticketGraph_seedInverse_orientationPathOperator {S : QFHEScheme} {κ L bits N m : ℕ}
    (P : Prover) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) :
    let pick := rspIndexedChoice C₀ modes.length d coins
    let windows := rspSourceKeepWindows pick modes.length N
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (p : NativeSourceLowFixedPath P S κ L windows family) (hSlots : m ≤ windows.before.length)
      {K : ℕ} (hLen : windows.before.length = K) (D : Finset (Fin K))
      (_hD : ∀ i : Fin K, i ∈ D ↔ (family (Fin.cast hLen.symm i)).isSome = true),
    let hFit : m ≤ (rspKeptIndices pick modes.length N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick modes.length N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick modes.length N m hFit
    let mode (j : Fin m) := decide (modes.getD j.val .computational = .computational)
    let request (q : Fin m → Ticket) := rspIndexedRequest C₀ d modes (originalGraphReticketCoins site q coins)
    ∀ (tickets : Fin m → Ticket) (a b : ∀ i, NativeSourceLowFreshLabel (family i))
      (copied : Fin K → Bool) (side : Bool),
    let key := (nativeSourceComputationKeyTableRegroup mode tickets).1
    let invert := originalRSPGraphSeedTickets mode key
    let I (i : Fin K) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let op (q : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)) :=
      let path := p.withFreshLabels (request q) fresh
      nativeSourceOrientationPathOperator (fun i => (path.retained (Fin.cast hLen.symm i) side).ideal)
        D I (fun i => (path.retained (Fin.cast hLen.symm i) side).marked) copied
        (cast (congrArg (Density P.n) hLen) path.trailing.2)
    op tickets a = op invert b := by
  intro pick windows family p hSlots K hLen D hD hFit site mode request tickets a b copied side key invert I op
  refine p.reticketGraph_orientationPathOperator P C₀ d modes coins hSlots hLen D hD tickets invert a b copied side ?_
  intro j _
  have hSlot : (if mode j then RSPComputationMode.computational else .equatorial) = modes.getD j.val .computational := by
    unfold mode
    cases modes.getD j.val .computational <;> rfl
  have h := congrArg Prod.fst (originalRSPGraphSeedTickets_sameAxisReply mode tickets j)
  dsimp only at h
  simpa only [hSlot] using h

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
