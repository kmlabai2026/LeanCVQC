import Theorems.Lem_QSampVerif_NativeSpectatorAmplitude
import Theorems.Lem_QSampVerif_RSPNativeMarkedPolicyRecord

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500

namespace QSampVerif.NativeWireGather

open QAlgorithms QAlgorithms.Complexity

theorem run_spectatorAmplitude {n k inputs outputs : ℕ} (L : Layout n inputs outputs)
    (live : Fin k ↪ Fin n) (hInput : ∀ j, L.input j ∉ Set.range live)
    (hOutput : ∀ j, L.output j ∉ Set.range live) (x : Qubits n) (φ : QState k) :
    runLayered (circuit L) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live (gatherBasis L x) φ :=
  Steane.runLayered_spectatorAmplitude_involution live (circuit L) (gatherBasis L)
    (gatherBasis_involution L) (run_circuit L)
    (fun x v => gatherBasis_replace L live (fun j i h => hInput i ⟨j,h⟩)
      (fun j i h => hOutput i ⟨j,h⟩) x v) x φ

end QSampVerif.NativeWireGather

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The prior abort input and its fresh carrier are fixed on a history
fiber, on which the literal CNOT preserves the live amplitudes. -/
theorem priorAbortLoad_spectatorAmplitude {n rounds extra k : ℕ} (i : Fin rounds)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hOld : ∀ j : Fin rounds, j < i → attemptPlacement n rounds extra j (outcome n .abortNext) ∉ Set.range live)
    (hDest : priorAbortPort n rounds extra i ∉ Set.range live)
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    runLayered (priorAbortLoad n rounds extra i) (Steane.spectatorAmplitude live x φ) =
      Steane.spectatorAmplitude live (Function.update x (priorAbortPort n rounds extra i)
        (xor (x (priorAbortPort n rounds extra i)) (priorAbortRead i x))) φ := by
  let dest := priorAbortPort n rounds extra i
  let carry (y : Qubits (arenaWidth n rounds extra)) := Function.update y dest (xor (y dest) (priorAbortRead i y))
  have hOffProver (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range (proverCore n) := by
    rintro ⟨j,hj⟩
    exact (kept n).outcomeOff w hw ⟨regularTagInputWire n j,hj⟩
  have hRead (y : Qubits (arenaWidth n rounds extra)) : priorAbortRead i (carry y) = priorAbortRead i y := by
    apply priorAbortRead_agree
    intro j hj
    apply Function.update_of_ne
    exact attemptPlacement_disjoint_ancillas n rounds extra j i (ne_of_lt hj) _ _
      (hOffProver .abortNext (by decide)) (hOffProver .priorAbort (by decide))
  have hAt (y : Qubits (arenaWidth n rounds extra)) : carry y dest = xor (y dest) (priorAbortRead i y) :=
    Function.update_self _ _ _
  have hInv : Function.Involutive carry := by
    intro y
    funext j
    by_cases hj : j = dest
    · subst j
      rw [hAt (carry y),hRead,hAt y]
      cases y dest <;> cases priorAbortRead i y <;> rfl
    · exact (Function.update_of_ne hj _ _).trans (Function.update_of_ne hj _ _)
  apply Steane.runLayered_spectatorAmplitude_involution live (priorAbortLoad n rounds extra i) carry hInv
    (priorAbortLoad_apply i) _ x φ
  intro y v
  have hReadLive : priorAbortRead i (Steane.replaceBits live y v) = priorAbortRead i y :=
    priorAbortRead_agree i _ _ (fun j hj => Steane.replaceBits_outside _ _ _ _ (hOld j hj))
  have hDestLive : Steane.replaceBits live y v dest = y dest := Steane.replaceBits_outside _ _ _ _ hDest
  funext j
  by_cases hLive : j ∈ Set.range live
  · obtain ⟨u,rfl⟩ := hLive
    have hu : live u ≠ dest := fun h => hDest ⟨u,h⟩
    rw [Steane.replaceBits_inside]
    exact (Function.update_of_ne hu _ _).trans (Steane.replaceBits_inside _ _ _ _)
  · rw [Steane.replaceBits_outside _ _ _ _ hLive]
    by_cases hj : j = dest
    · subst j
      change Function.update (Steane.replaceBits live y v) dest _ dest = Function.update y dest _ dest
      rw [Function.update_self,Function.update_self,hDestLive,hReadLive]
    · exact (Function.update_of_ne hj _ _).trans
        ((Steane.replaceBits_outside _ _ _ _ hLive).trans (Function.update_of_ne hj _ _).symm)

end QSampVerif.HNTest.NativeLabel
