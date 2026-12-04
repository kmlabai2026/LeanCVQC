import Theorems.Lem_QSampVerif_ProtocolTargetPauliOutputReference
import Theorems.Lem_QSampVerif_ProtocolTargetClearLowMass

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

/-- On the same complete arbitrary-prover adaptive path, the original
Born weight splits into one nonnegative compiled-law coefficient and
the positive weight of histories with a first high Pauli packet. All
original uniform pads are averaged before this split. -/
theorem targetChronological_bornReplay_lowHigh {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (tr : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (orders : ℕ → Fin 3 → Bool) (hOrder : ∀ i : Fin (Last lam C), orders i = b.order i)
    (aux : Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (ξ₀ : targetGatePastBasis v lam C Unit 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path (output : Qubits C.outW.length) := targetNativePauliPath_adaptive π cap b output P next start a tr
    let z : Qubits C.outW.length := fun _ => false
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
    let U := targetChronologicalPrepare Unit hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let ψ₀ : B 0 → ℂ := targetClearGateState v lam C orders 0 ξ₀ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let Ω := nativePacketUniformReference (B (physicalReadPathEnd 0 count))
    let select (j : ℕ) := (path z).select j ((path z).raw j)
    let accept (output : Qubits C.outW.length) (j : ℕ) (_ : Word m j) := (path output).accept j
    let clearMass (output : Qubits C.outW.length) (q : FutureUseMasks m 0 count) :=
      ∑ y : FutureUseOutcomes m select (accept output) 0 count,
        nativePlainMass (loadedSuffixPlain m B U select (accept output) 0 count q y ψ₀)
    let weight (q : FutureUseMasks m 0 count) := refMass Ω ((path z).fixedDirectPauliOperator W 0 count q G)
    let firstHigh (q : FutureUseMasks m 0 count) := targetEarliestHighPacket v lam C
      (fun j => nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 count).symm q) j)
    let high (output : Qubits C.outW.length) := ∑ q : FutureUseMasks m 0 count,
      if (firstHigh q).isSome then weight q * clearMass output q else 0
    (∀ output, 0 ≤ high output) ∧
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∀ output,
      (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
        (∑ p : OriginalTargetPadTape π split tracks b, if (path output).passes 0 count (E p).1 then
          bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ₀))).2 else 0) =
      coeff * compiledTargetLaw lam C (some (List.ofFn output)) + high output := by
  intro B m count path z E W U pads ψ₀ Ω select accept clearMass weight firstHigh high
  let Tape := FutureUseMasks m 0 count
  have hΩ : Ω.PosSemidef := nativePacketUniformReference_posSemidef (B (physicalReadPathEnd 0 count))
  have hWeight (q : Tape) : 0 ≤ weight q :=
    (RCLike.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same ((path z).fixedDirectPauliOperator W 0 count q G)).trace_nonneg).1
  have hClear (output : Qubits C.outW.length) (q : Tape) : 0 ≤ clearMass output q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · intro output
    apply Finset.sum_nonneg
    intro q _
    split
    · exact mul_nonneg (hWeight q) (hClear output q)
    · exact le_rfl
  have hLocal (q : Tape) : ∃ c : ℝ, 0 ≤ c ∧ ∀ output,
      (if (firstHigh q).isSome then 0 else weight q * clearMass output q) =
        c * compiledTargetLaw lam C (some (List.ofFn output)) := by
    cases hq : firstHigh q with
    | none =>
      have h := targetChronologicalClearMass_lowCoefficient Unit hOut π split tracks cap b
        (path z).step (path z).msg (path z).raw orders hOrder aux ξ₀ q hq
      obtain ⟨c,hc,he⟩ := h
      refine ⟨weight q*c,mul_nonneg (hWeight q) hc,?_⟩
      intro output
      have hClearEq : clearMass output q = c * compiledTargetLaw lam C (some (List.ofFn output)) := he output
      simp only [Option.isSome_none,Bool.false_eq_true,if_false,hClearEq,mul_assoc]
    | some f =>
      refine ⟨0,le_rfl,?_⟩
      intro output
      simp only [Option.isSome_some,if_true,zero_mul]
  choose coeff hCoeff hEq using hLocal
  refine ⟨∑ q : Tape, coeff q,Finset.sum_nonneg (fun q _ => hCoeff q),?_⟩
  intro output
  have hExpansion :
      (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
        (∑ p : OriginalTargetPadTape π split tracks b, if (path output).passes 0 count (E p).1 then
          bornWeight (adaptivePath P next start count a tr (G *ᵥ (pads p 0 *ᵥ ψ₀))).2 else 0) =
        ∑ q : Tape, weight q * clearMass output q :=
    targetChronological_bornReplay_plainMass hOut π split tracks cap b output z P next start a tr hLen G ψ₀
  rw [hExpansion]
  change _ = _ + ∑ q : Tape, if (firstHigh q).isSome then weight q * clearMass output q else 0
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← hEq q output]
  by_cases hh : (firstHigh q).isSome <;> simp [hh]

end QSampVerif
