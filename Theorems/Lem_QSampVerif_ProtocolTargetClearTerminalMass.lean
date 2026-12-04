import Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalHandoff
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalFaultLabels
import Theorems.Lem_QSampVerif_NativePacketPlainSums

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

private theorem targetTerminal_totalClock (lam : ℕ) (C : TargetCircuit) :
    C.outW.length+Start lam C = (targetReadRounds lam C).length := by
  rw [targetReadRounds_length_eq,targetTerminalWires_length,Nat.add_comm]

/-- The clear factor of the physical Pauli history has a compiled
sample factor after a compatible low-weight gate prefix. A hit on a
checked terminal trap makes the same full row sum zero. -/
theorem targetChronologicalClearTerminalMass {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : ∀ j, Word (targetReadPadWidth v lam C) j × Word (targetReadPadWidth v lam C) j)
    (hGateLow : ∀ j, j < Start lam C → targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (q j)) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := Start lam C
    let h := C.outW.length
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := path.select j (path.raw j)
    let accept (j : ℕ) (_ : Word m j) := path.accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    let Q := futureUseMasksEquiv m 0 k (fun j => q (0+j.val))
    let whole := futureUseMasksEquiv m 0 count (fun j => q (0+j.val))
    let flat := (targetTerminalReadWord v lam C (fun j => (q (k+j.val)).1),
      targetTerminalReadWord v lam C (fun j => (q (k+j.val)).2))
    let noFlip := ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h flat j)
    let gateMass := ∑ y : FutureUseOutcomes m select accept 0 k,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 k Q y ψ₀)
    let mass := ∑ y : FutureUseOutcomes m select accept 0 count,
      nativePlainMass (loadedSuffixPlain m B U select accept 0 count whole y ψ₀)
    ((∀ j : Fin h, targetRoundLowWeight v ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val))) →
      mass = if noFlip then compiledTargetLaw lam C (some (List.ofFn output)) * gateMass else 0) ∧
    (∀ j : Fin h, ¬targetRoundAvoidsTraps v π ((targetReadRounds lam C)[k+j.val]?) (q (k+j.val)) → mass = 0) := by
  intro B m k h count path select accept U ψ₀ Q whole flat noFlip gateMass mass
  let tail := futureUseMasksEquiv m k h (fun j => q (k+j.val))
  let endEq : k = physicalReadPathEnd 0 k := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
  let prefixRow (y : FutureUseOutcomes m select accept 0 k) :=
    loadedSuffixPlain m B U select accept 0 k Q y ψ₀
  let suffixMass (y : FutureUseOutcomes m select accept 0 k) :=
    ∑ z : FutureUseOutcomes m select accept k h,
      nativePlainMass (loadedSuffixPlain m B U select accept k h tail z
        (prefixRow y ∘ Equiv.cast (congrArg B endEq)))
  have hConcat : mass = ∑ y : FutureUseOutcomes m select accept 0 k, suffixMass y := by
    have hJoin := nativePacketPlainConcat_sum m U select accept 0 k h endEq (targetTerminal_totalClock lam C) Q tail ψ₀
    rw [show nativePacketLabelConcatAt m 0 k h endEq (targetTerminal_totalClock lam C) (Q,tail) = whole from
      nativePacketLabelConcatAt_table m q 0 k h endEq (targetTerminal_totalClock lam C)] at hJoin
    exact hJoin
  have hCoeff (y : FutureUseOutcomes m select accept 0 k) :
      ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).card < 3^v) →
        suffixMass y = if noFlip then
          compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass (prefixRow y) else 0) ∧
      (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).map π.symm.toEmbedding ⊆
        MeasurementBasis.z.unchecked → suffixMass y = 0) := by
    obtain ⟨ξ,hInput,hMass⟩ := targetClearPrefix_terminalInput R hOut π split tracks cap b output step msg raw
      orders hOrder aux ξ₀ q hGateLow y
    have hIn : prefixRow y ∘ Equiv.cast (congrArg B endEq) =
        targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
          targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl := hInput
    have hP : nativePlainMass (prefixRow y) = nativePlainMass ξ := hMass
    unfold suffixMass
    rw [hIn,hP]
    have hTerminal := targetChronologicalTerminal_plainMass R hOut π split tracks cap b output step msg raw ξ tail
    have hTail : (futureUseMasksEquiv m k h).symm tail = fun j : Fin h => q (k+j.val) :=
      (futureUseMasksEquiv m k h).symm_apply_apply _
    let table := (futureUseMasksEquiv m k h).symm tail
    let tableFlat := (targetTerminalReadWord v lam C (fun j => (table j).1),
      targetTerminalReadWord v lam C (fun j => (table j).2))
    let terminalMass := ∑ z : FutureUseOutcomes m select accept k h,
      nativePlainMass (loadedSuffixPlain m B U select accept k h tail z
        (targetTerminalDeleteInput v lam C (targetGoodTerminalAmplitude v lam C hOut ξ) ∘
          targetTerminalChronologicalEquivAt R hOut split tracks k le_rfl))
    change ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h tableFlat j)).card < 3^v) →
      terminalMass = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h tableFlat j)
        then compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass ξ else 0) ∧
      (∀ j, ¬(MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h tableFlat j)).map π.symm.toEmbedding ⊆
        MeasurementBasis.z.unchecked → terminalMass = 0) at hTerminal
    have hFlat : tableFlat = flat := by
      unfold tableFlat table
      rw [hTail]
    rw [hFlat] at hTerminal
    exact hTerminal
  rw [hConcat]
  constructor
  · intro hLow
    have hTerminalLow (j : Fin h) : (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h flat j)).card < 3^v :=
      (targetTerminalFaultLabels π (fun t => q (k+t.val)) j).1.mp (hLow j)
    by_cases hv : noFlip
    · rw [if_pos hv]
      calc
        _ = ∑ y : FutureUseOutcomes m select accept 0 k,
          compiledTargetLaw lam C (some (List.ofFn output)) * nativePlainMass (prefixRow y) :=
          Finset.sum_congr rfl (fun y _ => by rw [(hCoeff y).1 hTerminalLow,if_pos hv])
        _ = _ := (Finset.mul_sum ..).symm
    · rw [if_neg hv]
      exact Finset.sum_eq_zero (fun y _ => by rw [(hCoeff y).1 hTerminalLow,if_neg hv])
  · intro j hTrap
    have h := fun pass => hTrap ((targetTerminalFaultLabels π (fun t => q (k+t.val)) j).2.mpr pass)
    exact Finset.sum_eq_zero (fun y _ => (hCoeff y).2 j h)

end QSampVerif
