import Theorems.Lem_QSampVerif_ProtocolTargetOrderReference
import Theorems.Lem_QSampVerif_ProtocolTargetOrderHighWeight
import Theorems.Lem_QSampVerif_ProtocolTargetNativeClearHistory
import Theorems.Lem_QSampVerif_ProtocolTargetClearRefinementBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 5400000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The indexed complete native ciphertext/clear sum has the original
first-high trap budget. The ciphertext announcements can depend on
the common physical selected-member table and the complete public
prover history. The hidden clear refinements use the original order
bits and every actual compatible strict decoder row. -/
theorem targetChronologicalOrderedHighMass_le_mean {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ * (∑ s, refMass (nativePacketUniformReference
      (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s)) ≤ budget) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let D := TargetStrictDecodedTape lam C
    let decoded (d : D) := (d.padRefinement (fun _ => false)).ccz
    let physical (s : Orders lam C) := targetChronologicalPrepare (v := v) R hOut split tracks
      (targetPhysicalCCZTable s) none
    let weight (s : Orders lam C) (history : Hist) :=
      refMass (nativePacketUniformReference (B count))
        (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ => physical s j) (G s) count history)
    let clear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (history : Hist) (d : D) :=
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step history (d.padRefinement o) d.2.2
        (targetClearInitialCore ξ)
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
        ∑ history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
        if (targetNativeHistoryFirstHigh v lam C step history).isSome then
          ∑ d : TargetStrictDecodedTape lam C, weight (targetCCZOrderSelectorsEquiv lam C (decoded d) o) history * clear o π history d
        else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * budget := by
  intro B m count Hist read D decoded physical weight clear
  let : Fintype Hist := inferInstanceAs (Fintype (NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length))
  let : Fintype D := inferInstanceAs (Fintype (TargetStrictDecodedTape lam C))
  have hWeight (s : Orders lam C) (history : Hist) : 0 ≤ weight s history := by
    let Ω := nativePacketUniformReference (B count)
    let K := nativePreparedPacketDirectHistoryOperator m step read (next s) initial
      (fun j _ => physical s j) (G s) count history
    exact (RCLike.nonneg_iff.mp ((nativePacketUniformReference_posSemidef (B count)).mul_mul_conjTranspose_same K).trace_nonneg).1
  have hPlain (s : Orders lam C) (π : Equiv.Perm (Positions v)) (history : Hist) :
      (∑ d : D, clear ((targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s) π history d) ≤ 1 := by
    let order (d : D) := (targetCCZOrderSelectorsEquiv lam C (decoded d)).symm s
    let q := futureUseMasksEquiv m 0 count (fun j => targetNativeHistoryLabel step history (0+j.val))
    let raw (j : ℕ) := read j [] (nativePacketHistoryCut m step history j).1
    have h := targetChronologicalClearRefinements_mass_le R hOut π split tracks order raw q (targetClearInitialCore ξ)
    exact h.trans ((targetClearInitialCore_mass ξ).trans_le hξ)
  have hTrap (o : Orders lam C) (π : Equiv.Perm (Positions v)) (history : Hist) (d : D)
      (fault : NativePacketHighRead v) (hFirst : targetNativeHistoryFirstHigh v lam C step history = some fault)
      (hit : ¬ fault.support.map π.symm.toEmbedding ⊆ fault.basis.unchecked) :
      clear o π history d = 0 :=
    targetChronologicalClearHistoryWeight_firstHighZero R hOut π split tracks cap step history
      (d.padRefinement o) d.2.2 aux ξ fault hFirst hit
  have hTotal (s : Orders lam C) : (∑ history : Hist, weight s history) =
      refMass (nativePacketUniformReference (B 0)) (G s) :=
    targetChronologicalHistory_reference hOut split tracks (targetPhysicalCCZTable s) step read (next s) initial (G s)
  have hAverage : (Fintype.card (Orders lam C) : ℝ)⁻¹ * (∑ s, ∑ q : Hist, weight s q) ≤ budget := by
    simp only [hTotal]
    exact hBudget
  exact targetCCZOrderSelectors_firstHigh_le_mean lam C step decoded weight clear hWeight hPlain hTrap budget hAverage

theorem targetChronologicalOrderedHighMass_le {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : ∀ s, refMass (nativePacketUniformReference
      (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s) ≤ budget) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let D := TargetStrictDecodedTape lam C
    let decoded (d : D) := (d.padRefinement (fun _ => false)).ccz
    let physical (s : Orders lam C) := targetChronologicalPrepare (v := v) R hOut split tracks
      (targetPhysicalCCZTable s) none
    let weight (s : Orders lam C) (history : Hist) :=
      refMass (nativePacketUniformReference (B count))
        (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ => physical s j) (G s) count history)
    let clear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (history : Hist) (d : D) :=
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step history (d.padRefinement o) d.2.2
        (targetClearInitialCore ξ)
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
        ∑ history : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
        if (targetNativeHistoryFirstHigh v lam C step history).isSome then
          ∑ d : TargetStrictDecodedTape lam C, weight (targetCCZOrderSelectorsEquiv lam C (decoded d) o) history * clear o π history d
        else 0) ≤ (2 / 3 : ℝ) ^ (3^v) * budget :=
  targetChronologicalOrderedHighMass_le_mean R hOut split tracks cap step next initial G aux ξ hξ budget
    (targetCCZPhysicalSelectorMean_le _ budget hBudget)


end QSampVerif
