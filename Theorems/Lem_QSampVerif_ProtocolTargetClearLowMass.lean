import Theorems.Lem_QSampVerif_NativePacketAbsoluteWords
import Theorems.Lem_QSampVerif_ProtocolTargetClearGateMass
import Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalMass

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
private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

/-- A fixed all-low native Fourier tape contributes one nonnegative
coefficient independent of the original terminal sample. The same
literal transcript and internal strict refinement are shared. -/
theorem targetChronologicalClearMass_lowCoefficient {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (ξ₀ : R → ℂ)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let qAt := nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 count).symm q)
    let path (output : Qubits C.outW.length) := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := (path (fun _ => false)).select j ((path (fun _ => false)).raw j)
    let accept (output : Qubits C.outW.length) (j : ℕ) (_ : Word m j) := (path output).accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks 0 (Nat.zero_le _))
    targetEarliestHighPacket v lam C (fun j => qAt j) = none →
      ∃ a : ℝ, 0 ≤ a ∧ ∀ output,
        (∑ y : FutureUseOutcomes m select (accept output) 0 count,
          nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 count q y ψ₀)) =
          a * compiledTargetLaw lam C (some (List.ofFn output)) := by
  intro B m count qAt path select accept U ψ₀ hNone
  let k := Start lam C
  let h := C.outW.length
  let z₀ : Qubits h := fun _ => false
  have hLength : count = k+h := by
    change (targetReadRounds lam C).length = _
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
  have hLow (j : ℕ) (hj : j < count) : targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (qAt j) :=
    (targetEarliestHighPacket_none v lam C (fun t => qAt t)).mp hNone ⟨j,hj⟩
  have hGateLow (j : ℕ) (hj : j < k) : targetRoundLowWeight v ((targetReadRounds lam C)[j]?) (qAt j) :=
    hLow j (hj.trans_le (by rw [hLength]; exact Nat.le_add_right ..))
  have hTerminalLow (j : Fin h) : targetRoundLowWeight v ((targetReadRounds lam C)[k+j.val]?) (qAt (k+j.val)) :=
    hLow (k+j.val) (by rw [hLength]; exact Nat.add_lt_add_left j.isLt _)
  let prefixTape := futureUseMasksEquiv m 0 k (fun j => qAt (0+j.val))
  let gateMass (output : Qubits h) := ∑ y : FutureUseOutcomes m select (accept output) 0 k,
    nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 k prefixTape y ψ₀)
  let flat := (targetTerminalReadWord v lam C (fun j => (qAt (k+j.val)).1),
    targetTerminalReadWord v lam C (fun j => (qAt (k+j.val)).2))
  let noFlip := ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h flat j)
  let a := if noFlip then gateMass z₀ else 0
  have hNonneg : 0 ≤ gateMass z₀ := Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨a,by unfold a; split <;> first | exact hNonneg | exact le_rfl,?_⟩
  intro output
  have hGateMass : gateMass output = gateMass z₀ :=
    targetChronologicalClearGateMass_output_eq R hOut π split tracks cap b output z₀ step msg raw prefixTape ψ₀
  have hMass := (targetChronologicalClearTerminalMass R hOut π split tracks cap b output step msg raw
    orders hOrder aux ξ₀ qAt hGateLow).1 hTerminalLow
  change (∑ y : FutureUseOutcomes m select (accept output) 0 count,
    nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 count
      (futureUseMasksEquiv m 0 count (fun j => qAt (0+j.val))) y ψ₀)) =
      if noFlip then compiledTargetLaw lam C (some (List.ofFn output)) * gateMass output else 0 at hMass
  rw [show futureUseMasksEquiv m 0 count (fun j => qAt (0+j.val)) = q from
    nativePacketAbsoluteLabels_roundtrip m count q,hGateMass] at hMass
  rw [hMass]
  by_cases hp : noFlip
  · rw [if_pos hp,show a = gateMass z₀ from if_pos hp,mul_comm]
  · rw [if_neg hp,show a = 0 from if_neg hp,zero_mul]

end QSampVerif
