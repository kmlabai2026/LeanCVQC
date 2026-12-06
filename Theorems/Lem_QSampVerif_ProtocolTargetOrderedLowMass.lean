import Theorems.Lem_QSampVerif_ProtocolTargetNativeClearLow
import Theorems.Lem_QSampVerif_ProtocolTargetOrderReference

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The strict logical gate records are indexed once per original gate,
independently of the last decoded sample. -/
abbrev TargetStrictGateTape (lam : ℕ) (C : TargetCircuit) :=
  (TargetHadamardIndex lam C → BellLabel) × (TargetCCZIndex lam C → UseDecodedRecord)

/-- Add the terminal sample to the fixed original gate records. -/
def TargetStrictGateTape.withOutput {lam : ℕ} {C : TargetCircuit} (d : TargetStrictGateTape lam C)
    (z : Qubits C.outW.length) : TargetStrictDecodedTape lam C := (d.1,d.2,z)

theorem targetStrictDecodedTape_sum {lam : ℕ} {C : TargetCircuit} (f : TargetStrictDecodedTape lam C → ℝ) :
    (∑ d : TargetStrictDecodedTape lam C, f d) =
      ∑ z : Qubits C.outW.length, ∑ d : TargetStrictGateTape lam C, f (d.withOutput z) := by
  let E : Qubits C.outW.length × TargetStrictGateTape lam C ≃ TargetStrictDecodedTape lam C :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)
  calc
    _ = ∑ p : Qubits C.outW.length × TargetStrictGateTape lam C, f (p.2.withOutput p.1) :=
      (Fintype.sum_equiv E (fun p => f (p.2.withOutput p.1)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

/-- The original target's low collected mass is proportional to the
compiled sample law. The ciphertext mass can depend on the trap permutation, the selected
physical members, and the complete adaptive native records. -/
theorem targetChronologicalOrderedLowMass_weightedOrder {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ : targetGatePastBasis v lam C R 0 → ℂ)
    (mass : Orders lam C → Orders lam C → Equiv.Perm (Positions v) → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (hMass : ∀ o s π H, 0 ≤ mass o s π H) :
    let Hist := NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length
    let D := TargetStrictGateTape lam C
    let b (d : D) (o : Orders lam C) := (d.withOutput (fun _ => false)).padRefinement o
    let clear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : D) (z : Qubits C.outW.length) :=
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (b d o) z (targetClearInitialCore ξ)
    let weight (o : Orders lam C) (d : D) := mass o (targetCCZOrderSelectorsEquiv lam C (b d (fun _ => false)).ccz o)
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∀ z : Qubits C.outW.length,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (targetNativeHistoryFirstHigh v lam C step H).isSome then 0
          else ∑ d : TargetStrictGateTape lam C, weight o d π H * clear o π H d z) =
        coeff * compiledTargetLaw lam C (some (List.ofFn z)) := by
  intro Hist D b clear weight
  let : Fintype Hist := inferInstanceAs (Fintype (NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length))
  let : Fintype D := inferInstanceAs (Fintype (TargetStrictGateTape lam C))
  have hLocal (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) :
      ∃ a : ℝ, 0 ≤ a ∧ ∀ z : Qubits C.outW.length,
        (if (targetNativeHistoryFirstHigh v lam C step H).isSome then 0 else ∑ d : D, weight o d π H * clear o π H d z) =
          a * compiledTargetLaw lam C (some (List.ofFn z)) := by
    cases hFirst : targetNativeHistoryFirstHigh v lam C step H with
    | some fault => exact ⟨0,le_rfl,fun z => by simp only [Option.isSome_some,if_true,zero_mul]⟩
    | none =>
      have hGate (d : D) : ∃ a : ℝ, 0 ≤ a ∧ ∀ z : Qubits C.outW.length,
          clear o π H d z = a * compiledTargetLaw lam C (some (List.ofFn z)) :=
        targetChronologicalClearHistoryWeight_lowCoefficient R hOut π split tracks cap step H (b d o) aux ξ hFirst
      choose a ha hEq using hGate
      refine ⟨∑ d : D, weight o d π H * a d,Finset.sum_nonneg (fun d _ => mul_nonneg (hMass o _ π H) (ha d)),?_⟩
      intro z
      simp only [Option.isSome_none,Bool.false_eq_true,if_false,hEq,← mul_assoc,Finset.sum_mul]
  choose a ha hEq using hLocal
  let cπ := (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹
  let co := (Fintype.card (Orders lam C) : ℝ)⁻¹
  refine ⟨cπ*(co*∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v), ∑ H : Hist, a o π H),?_,?_⟩
  · refine mul_nonneg (by dsimp [cπ]; positivity) (mul_nonneg (by dsimp [co]; positivity) ?_)
    exact Finset.sum_nonneg fun o _ => Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun H _ => ha o π H
  · intro z
    calc
      _ = cπ * (co * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v), ∑ H : Hist,
          a o π H * compiledTargetLaw lam C (some (List.ofFn z))) := by
        apply congrArg (fun t : ℝ => cπ * (co * t))
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun π _ => ?_
        exact Finset.sum_congr rfl fun H _ => hEq o π H z
      _ = _ := by simp only [← Finset.sum_mul, ← mul_assoc]

theorem targetChronologicalOrderedLowMass_weighted {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ : targetGatePastBasis v lam C R 0 → ℂ)
    (mass : Orders lam C → Equiv.Perm (Positions v) → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (hMass : ∀ s π H, 0 ≤ mass s π H) :
    let Hist := NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length
    let D := TargetStrictGateTape lam C
    let b (d : D) (o : Orders lam C) := (d.withOutput (fun _ => false)).padRefinement o
    let clear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : D) (z : Qubits C.outW.length) :=
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (b d o) z (targetClearInitialCore ξ)
    let weight (o : Orders lam C) (d : D) := mass (targetCCZOrderSelectorsEquiv lam C (b d (fun _ => false)).ccz o)
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∀ z : Qubits C.outW.length,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (targetNativeHistoryFirstHigh v lam C step H).isSome then 0
          else ∑ d : TargetStrictGateTape lam C, weight o d π H * clear o π H d z) =
        coeff * compiledTargetLaw lam C (some (List.ofFn z)) :=
  targetChronologicalOrderedLowMass_weightedOrder R hOut split tracks cap step aux ξ
    (fun _ s π H => mass s π H) (fun _ s π H => hMass s π H)

theorem targetChronologicalOrderedLowMass_compiled {n v lam : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ : targetGatePastBasis v lam C R 0 → ℂ)
    (mass : Orders lam C → NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length → ℝ)
    (hMass : ∀ s H, 0 ≤ mass s H) :
    let Hist := NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length
    let D := TargetStrictGateTape lam C
    let b (d : D) (o : Orders lam C) := (d.withOutput (fun _ => false)).padRefinement o
    let clear (o : Orders lam C) (π : Equiv.Perm (Positions v)) (H : Hist) (d : D) (z : Qubits C.outW.length) :=
      targetChronologicalClearHistoryWeight R hOut π split tracks cap step H (b d o) z (targetClearInitialCore ξ)
    let weight (o : Orders lam C) (d : D) := mass (targetCCZOrderSelectorsEquiv lam C (b d (fun _ => false)).ccz o)
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∀ z : Qubits C.outW.length,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        ((Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ o : Orders lam C, ∑ π : Equiv.Perm (Positions v),
          ∑ H : NativePacketPauliHistory (targetReadPadWidth v lam C) step (targetReadRounds lam C).length,
          if (targetNativeHistoryFirstHigh v lam C step H).isSome then 0
          else ∑ d : TargetStrictGateTape lam C, weight o d H * clear o π H d z) =
        coeff * compiledTargetLaw lam C (some (List.ofFn z)) :=
  targetChronologicalOrderedLowMass_weighted R hOut split tracks cap step aux ξ
    (fun s _ H => mass s H) (fun s _ H => hMass s H)

end QSampVerif
