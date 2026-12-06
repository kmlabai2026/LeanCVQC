import Theorems.Lem_QSampVerif_ProtocolTargetNativeOrderedHighMass
import Theorems.Lem_QSampVerif_ProtocolTargetOrderedLowMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 4900000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

private noncomputable def targetMean {O T H : Type} [Fintype O] [Fintype T] [Fintype H] (f : O → T → H → ℝ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ((Fintype.card O : ℝ)⁻¹ * ∑ o : O, ∑ t : T, ∑ h : H, f o t h)

private theorem targetMean_add {O T H : Type} [Fintype O] [Fintype T] [Fintype H] (f g : O → T → H → ℝ) :
    targetMean (fun o t h => f o t h + g o t h) = targetMean f + targetMean g := by
  simp only [targetMean,Finset.sum_add_distrib,mul_add]

private theorem targetMean_nonneg {O T H : Type} [Fintype O] [Fintype T] [Fintype H] (f : O → T → H → ℝ)
    (hf : ∀ o t h, 0 ≤ f o t h) : 0 ≤ targetMean f := by
  unfold targetMean
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun h _ => hf o t h))

private theorem targetMean_sum {O T H Z : Type} [Fintype O] [Fintype T] [Fintype H] [Fintype Z] (f : Z → O → T → H → ℝ) :
    (∑ z : Z, targetMean (f z)) = targetMean (fun o t h => ∑ z : Z, f z o t h) := by
  simp only [targetMean,← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]

/-- After the original private order is reindexed by the physical
members, the complete accepted native target mass is a compiled-law
part plus a nonnegative first-high part with the original trap budget.
A bounded clean preparation weight may depend on the hidden permutation and original private order. -/
theorem targetChronologicalOrderedAccepted_decompose_weightedOrderMean {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s)) ≤ budget) :
    ∀ (w : Orders lam C → Equiv.Perm (Positions v) → ℝ), (∀ o π, 0 ≤ w o π) → (∀ o π, w o π ≤ 1) →
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let weight (s : Orders lam C) (H : Hist) := refMass (nativePacketUniformReference (B count))
      (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ =>
        targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H)
    let term (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :=
      (w o π * weight (targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o) H) *
        targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2 (targetClearInitialCore ξ)
    let total (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
            ∑ d : TargetStrictGateTape lam C, term o π H (d.withOutput z))
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ total z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro w hw hBound B m count Hist read weight term total
  let _ : Fintype Hist := inferInstanceAs (Fintype (NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length))
  let first (H : Hist) := (targetNativeHistoryFirstHigh v lam C step H).isSome
  let collect (z : Qubits C.outW.length) (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :=
    ∑ d : TargetStrictGateTape lam C, term o π H (d.withOutput z)
  let low (z : Qubits C.outW.length) (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :=
    if first H then 0 else collect z o π H
  let high (z : Qubits C.outW.length) (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :=
    if first H then collect z o π H else 0
  have hWeight (s : Orders lam C) (H : Hist) : 0 ≤ weight s H := by
    let F := nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ =>
      targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H
    exact (RCLike.nonneg_iff.mp ((nativePacketUniformReference_posSemidef (B count)).mul_mul_conjTranspose_same F).trace_nonneg).1
  have hClear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :
      0 ≤ targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2 (targetClearInitialCore ξ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTerm (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :
      0 ≤ term o π H d := mul_nonneg (mul_nonneg (hw o π) (hWeight _ _)) (hClear o π H d)
  obtain ⟨coeff,hCoeff,hLow⟩ := targetChronologicalOrderedLowMass_weightedOrder R hOut split tracks cap step aux ξ
    (fun o s π H => w o π * weight s H) (fun o s π H => mul_nonneg (hw o π) (hWeight s H))
  refine ⟨coeff,hCoeff,fun z => targetMean (high z),?_,?_⟩
  · intro z
    refine ⟨targetMean_nonneg _ (fun o π H => ?_),?_⟩
    · unfold high collect
      split
      · exact Finset.sum_nonneg fun d _ => hTerm o π H (d.withOutput z)
      · exact le_rfl
    have hSplit (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :
        collect z o π H = low z o π H + high z o π H := by
      unfold low high
      by_cases h : first H <;> simp [h]
    have h := congrArg targetMean (funext fun o => funext fun π => funext fun H => hSplit o π H)
    change total z = targetMean (fun o π H => low z o π H + high z o π H) at h
    rw [targetMean_add] at h
    exact h.trans (congrArg (· + targetMean (high z)) (hLow z))
  · rw [targetMean_sum]
    have hSum (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :
        (∑ z : Qubits C.outW.length, high z o π H) = if first H then ∑ d, term o π H d else 0 := by
      unfold high collect
      by_cases h : first H
      · simp only [h,if_true]
        exact (targetStrictDecodedTape_sum (term o π H)).symm
      · simp [h]
    have hTotal := targetChronologicalOrderedHighMass_le_mean R hOut split tracks cap step next initial G aux ξ hξ budget hBudget
    calc
      _ = targetMean (fun o π H => if first H then ∑ d, term o π H d else 0) :=
        congrArg targetMean (funext fun o => funext fun π => funext fun H => hSum o π H)
      _ ≤ targetMean (fun o π H => if first H then ∑ d : TargetStrictDecodedTape lam C,
          weight (targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o) H *
            targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2
              (targetClearInitialCore ξ) else 0) := by
        unfold targetMean
        gcongr with o _ π _ H _
        dsimp only
        split
        · exact Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_left (hWeight _ _) (hBound o π)) (hClear o π H d))
        · exact le_rfl
      _ ≤ _ := hTotal

theorem targetChronologicalOrderedAccepted_decompose_weightedMean {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s)) ≤ budget) :
    ∀ (w : Equiv.Perm (Positions v) → ℝ), (∀ π, 0 ≤ w π) → (∀ π, w π ≤ 1) →
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let weight (s : Orders lam C) (H : Hist) := refMass (nativePacketUniformReference (B count))
      (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ =>
        targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H)
    let term (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :=
      (w π * weight (targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o) H) *
        targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2 (targetClearInitialCore ξ)
    let total (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
            ∑ d : TargetStrictGateTape lam C, term o π H (d.withOutput z))
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ total z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  fun w hw hW => targetChronologicalOrderedAccepted_decompose_weightedOrderMean R hOut split tracks cap step next initial
    G aux ξ hξ budget hBudget (fun _ π => w π) (fun _ π => hw π) (fun _ π => hW π)

theorem targetChronologicalOrderedAccepted_decompose_mean {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : (Fintype.card (Orders lam C) : ℝ)⁻¹ *
      (∑ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s)) ≤ budget) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let weight (s : Orders lam C) (H : Hist) := refMass (nativePacketUniformReference (B count))
      (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ =>
        targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H)
    let term (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :=
      weight (targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o) H *
        targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2 (targetClearInitialCore ξ)
    let total (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
            ∑ d : TargetStrictGateTape lam C, term o π H (d.withOutput z))
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ total z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  simpa only [one_mul] using targetChronologicalOrderedAccepted_decompose_weightedMean R hOut split tracks cap step next initial
    G aux ξ hξ budget hBudget (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

theorem targetChronologicalOrderedAccepted_decompose {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Orders lam C → Transcript → Str) (initial : Transcript)
    (G : Orders lam C → Matrix (Qubits n) (targetChronologicalBasis v lam C R hOut split tracks 0) ℂ)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ : targetGatePastBasis v lam C R 0 → ℂ) (hξ : nativePlainMass ξ ≤ 1)
    (budget : ℝ)
    (hBudget : ∀ s, refMass (nativePacketUniformReference (targetChronologicalBasis v lam C R hOut split tracks 0)) (G s) ≤ budget) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let Hist := NativePacketPauliHistory m step count
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    let weight (s : Orders lam C) (H : Hist) := refMass (nativePacketUniformReference (B count))
      (nativePreparedPacketDirectHistoryOperator m step read (next s) initial (fun j _ =>
        targetChronologicalPrepare (v := v) R hOut split tracks (targetPhysicalCCZTable s) none j) (G s) count H)
    let term (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : TargetStrictDecodedTape lam C) :=
      weight (targetCCZOrderSelectorsEquiv lam C (d.padRefinement (fun _ => false)).ccz o) H *
        targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (d.padRefinement o) d.2.2 (targetClearInitialCore ξ)
    let total (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
            ∑ d : TargetStrictGateTape lam C, term o π H (d.withOutput z))
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ total z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  targetChronologicalOrderedAccepted_decompose_mean R hOut split tracks cap step next initial G aux ξ hξ budget
    (targetCCZPhysicalSelectorMean_le _ budget hBudget)


end QSampVerif
