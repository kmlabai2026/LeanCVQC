import Theorems.Lem_QSampVerif_ProtocolTargetNativeFirstHighLabels
import Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedGate

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3200000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) := NativeMeasuredWord (targetReadPadWidth v lam C j)

/-- The absolute Fourier labels of the original complete ciphertext
history. No Pauli label is assigned to a reply from a different cut. -/
noncomputable def targetNativeHistoryLabel {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (j : ℕ) : Word v lam C j × Word v lam C j :=
  if hj : j < (targetReadRounds lam C).length then
    nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history ⟨j,hj⟩
  else (0,0)

theorem targetNativeHistoryLabel_at {n v lam : ℕ} {C : TargetCircuit} (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (j : Fin (targetReadRounds lam C).length) :
    targetNativeHistoryLabel step history j.val =
      nativePacketHistoryLabelAt (targetReadPadWidth v lam C) step _ history j :=
  dif_pos j.isLt

/-- The clear row sum of the original direct reference history at a
fixed strict decoded refinement. The physical report and Fourier
indices are the same ones used in its ciphertext coefficient. -/
noncomputable def targetChronologicalClearHistoryWeight {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) : ℝ :=
  let B := targetChronologicalBasis v lam C R hOut split tracks
  let m := targetReadPadWidth v lam C
  let count := (targetReadRounds lam C).length
  let q := futureUseMasksEquiv m 0 count (fun i => targetNativeHistoryLabel step history (0+i.val))
  let select (j : ℕ) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    (nativePacketHistoryCut m step history j).1
  let accept (j : ℕ) (_ : Word v lam C j) := targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)
  let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
  let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
  let χ : B 0 → ℂ := targetClearLoadedGate orders 0 ψ ∘
    Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
  ∑ y : FutureUseOutcomes m select accept 0 count,
    nativePlainMass (loadedSuffixPlain m B U select accept 0 count q y χ)

/-- The compiled zero input at the original initial layout, with the
same coherent original retained source amplitude. -/
noncomputable def targetClearInitialCore {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (x : TargetGateLivePast v lam C R 0) : ℂ :=
  encodeRegister v (ambientWidth C.n (targetTicketBits lam C)) (Equiv.refl (Positions v))
    (fun _ => ⟨0,0⟩) (fun c (_ : Unit) => targetLogicalStateAt lam C 0 c) x.1 () * ξ x.2

theorem targetClearInitialCore_loaded {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (ξ : targetGatePastBasis v lam C R 0 → ℂ) :
    targetClearLoadedGate orders 0 (targetClearInitialCore ξ) = targetClearGateState v lam C orders 0 ξ := by
  funext x
  unfold targetClearLoadedGate targetClearInitialCore targetClearGateState
  ac_rfl

theorem targetClearInitialCore_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) : nativePlainMass (targetClearInitialCore ξ) = nativePlainMass ξ := by
  let o (j : ℕ) (g : Fin 3) := false
  calc
    _ = nativePlainMass (targetClearLoadedGate o 0 (targetClearInitialCore ξ)) :=
      (targetClearLoadedGate_mass o 0 (targetClearInitialCore ξ)).symm
    _ = _ := by rw [targetClearInitialCore_loaded,targetClearGateState_mass]

/-- The clear factor attached to the actual adaptive reference history
is zero if its first high-weight packet hits a checked trap, on the
original compiled input with its original fresh resources. -/
theorem targetChronologicalClearHistoryWeight_firstHighZero {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length)
    (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (fault : NativePacketHighRead v)
    (hFirst : targetNativeHistoryFirstHigh v lam C step history = some fault)
    (hTrap : ¬fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
    targetChronologicalClearHistoryWeight R hOut π split tracks cap step history b output
      (targetClearInitialCore ξ) = 0 := by
  let q := targetNativeHistoryLabel step history
  have hLabels :
      (fun i : Fin (targetReadRounds lam C).length => q i.val) = nativePacketHistoryLabelAt
        (targetReadPadWidth v lam C) step (targetReadRounds lam C).length history :=
    funext (fun j => targetNativeHistoryLabel_at step history j)
  let earliest := targetEarliestHighPacket v lam C (fun j => q j)
  have hEarliest : earliest.map Prod.snd = some fault := by
    unfold earliest
    rw [hLabels]
    exact hFirst
  obtain ⟨first,hFirst⟩ : ∃ first, earliest = some (first,fault) := by
    cases he : earliest with
    | none => simp only [he,Option.map_none,reduceCtorEq] at hEarliest
    | some pair =>
      obtain ⟨first,witness⟩ := pair
      have hw : witness = fault := Option.some.inj (by simpa only [he,Option.map_some] using hEarliest)
      exact ⟨first,congrArg (fun f => some (first,f)) hw⟩
  let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
  have hOrder (i : Fin (Last lam C)) : orders i = b.order i := dif_pos i.isLt
  let raw (j : ℕ) := (nativePacketHistoryCut (targetReadPadWidth v lam C) step history j).1
  unfold targetChronologicalClearHistoryWeight
  simp only [targetClearInitialCore_loaded]
  exact targetChronologicalClearMass_firstHighTrap R hOut π split tracks cap b output step (fun _ => [])
    raw orders hOrder aux ξ q first fault hFirst hTrap

end QSampVerif
