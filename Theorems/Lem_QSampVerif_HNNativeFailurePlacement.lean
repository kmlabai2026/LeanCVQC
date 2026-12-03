import Theorems.Lem_QSampVerif_HNSignedSpectators
import Theorems.Lem_QSampVerif_HNNativeWinPlacement

set_option autoImplicit false
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes ExtendedPauli
open scoped Matrix

private theorem bornWeight_bodyFibers {k d : ℕ} (e : Fin k ↪ Fin d) {I : Type*} [Fintype I]
    (ψ : I × Qubits d → ℂ) :
    bornWeight ψ = ∑ t : PayloadSpectators e,
      bornWeight (fun p : I × Qubits k => ψ (p.1, (wireSubsetBasisEquiv e).symm (p.2, t))) := by
  unfold bornWeight
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ i : I, ∑ t : PayloadSpectators e, ∑ a : Qubits k,
        ‖ψ (i, (wireSubsetBasisEquiv e).symm (a, t))‖ ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => sum_payloadFibers e (fun x => ‖ψ (i, x)‖ ^ 2)
    _ = _ := Finset.sum_comm

private theorem compiledFirstState_place_body {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme)
    (κ L ℓ : ℕ) (first : RoundStep k) (q : Str) (r : CompiledCHSHRecord S κ L ℓ first.outW.length)
    (ψ : QState d) (a : Qubits k) (t : PayloadSpectators e) :
    compiledCHSHFirstState S κ L ℓ (placeSourceRound e first) q ψ (placeFirstRecord e S κ L ℓ first r)
        ((wireSubsetBasisEquiv e).symm (a, t)) =
      compiledCHSHFirstState S κ L ℓ first q
        (fun x => ψ ((wireSubsetBasisEquiv e).symm (x, t))) r a := by
  rw [← compiledFirstOperator_mulVec, ← compiledFirstOperator_mulVec, compiledFirstOperator_place,
    NativeFirstSuccess.embedOp_mulVec_fiber, payload_split_data]
  simp only [Matrix.mulVec, dotProduct, payload_split_replace]

/-- The actual bad keep probability of the lifted study is exactly the sum
over spectator fibers. The signed GH extraction and its five-axis projection
introduce no dependence on any unacted-on copy or history qubit. -/
theorem physicalSourceFailure_place {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep k) (ψ : QState d) (decode : RSPFirstDecoder)
    (anchor : Fin 9) (axes : Fin 9 → Axis) :
    physicalSourceFailure S κ L (placeSourceRound e first) (placeSourceRound e B) ψ decode anchor axes =
      ∑ t : PayloadSpectators e, physicalSourceFailure S κ L first B
        (fun x => ψ ((wireSubsetBasisEquiv e).symm (x, t))) decode anchor axes := by
  let ℓ := Question.frameWidth 9
  let q := (preparationQuestion 9 axes).fixedCode ℓ
  let F := placeFirstRecord e S κ L (Question.frameWidth 9) first
  simp only [physicalSourceFailure, physicalBadAmplitude_bornWeight]
  rw [Finset.sum_comm]
  symm
  refine Fintype.sum_equiv F _ _ (fun r => ?_)
  dsimp only [F]
  rw [decodedLabel_placeFirstRecord e S κ L (Question.frameWidth 9) first r _ decode]
  let v := compiledCHSHFirstState S κ L ℓ (placeSourceRound e first) q ψ (placeFirstRecord e S κ L ℓ first r)
  let z (t : PayloadSpectators e) := compiledCHSHFirstState S κ L ℓ first q
    (fun x => ψ ((wireSubsetBasisEquiv e).symm (x, t))) r
  let lab := decodedLabel S κ L ℓ r q decode
  let D := sourceSignedDilation (placeSourceRound e B) anchor *ᵥ v
  let A (t : PayloadSpectators e) := sourceSignedDilation B anchor *ᵥ z t
  let P := canonicalPreparationProjector (Qubits d) axes lab
  let P' := canonicalPreparationProjector (Qubits k) axes lab
  change (∑ t : PayloadSpectators e, bornWeight ((1 - P') *ᵥ A t)) = bornWeight ((1 - P) *ᵥ D)
  rw [bornWeight_bodyFibers e]
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg bornWeight
  funext ⟨i, a⟩
  have hD (j : MinusTag 9) (b : Qubits k) : D (j, (wireSubsetBasisEquiv e).symm (b, t)) = A t (j, b) := by
    have hV : (fun x => v ((wireSubsetBasisEquiv e).symm (x, t))) = z t :=
      funext fun x => compiledFirstState_place_body e S κ L ℓ first q r ψ x t
    change (sourceSignedDilation (placeSourceRound e B) anchor *ᵥ v) _ = _
    rw [sourceSignedDilation_place_body, hV]
  have hP : (P' *ᵥ A t) (i, a) = (P *ᵥ D) (i, (wireSubsetBasisEquiv e).symm (a, t)) := by
    change (canonicalPreparationProjector (Qubits k) axes lab *ᵥ A t) (i, a) =
      (canonicalPreparationProjector (Qubits d) axes lab *ᵥ D) (i, (wireSubsetBasisEquiv e).symm (a, t))
    rw [canonicalPreparationProjector_mulVec_body, canonicalPreparationProjector_mulVec_body]
    simp only [hD]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hD, hP]

/-- The exact conditional bad-keep expectation after the repeated prefix
is the physical source failure of the two rounds placed on its output port. -/
theorem nativePrefix_circuitEffect_failure {k d : ℕ} (reps : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep k) (decode : RSPFirstDecoder) (anchor : Fin 9) (axes : Fin 9 → Axis) :
    let ℒ := onBanks reps payload event hSep
    let w := fallbackWire ℒ
    circuitEffect reps payload event hSep program (physicalSourceBadEffect S κ L first B decode anchor axes) =
      physicalSourceFailure S κ L (placeSourceRound w first) (placeSourceRound w B)
        (runLayered (circuit ℒ program) (zeroState (width reps k d))) decode anchor axes := by
  simp only [circuitEffect, ← sourceEffectValue_quadratic, sourceEffectValue_embed,
    physicalSourceFailure_place, physicalSourceBadEffect_value]

end QSampVerif.HNTest.NativeLabel
