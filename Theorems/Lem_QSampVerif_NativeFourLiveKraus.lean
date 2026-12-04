import Theorems.Lem_QSampVerif_NativeFourOriginalLiveReference

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n

/-- Actual accepted Four Kraus law on the original before and after live
coordinates. Untouched live words and the arbitrary memory stay paired
with the literal observed response in the same physical prover basis. -/
theorem nativeFourLiveResponse_physical_twirl {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype L₀] [Fintype L₁] [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ Copies n × B) (after : L₁ ≃ Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (L₀ × S) ℂ)
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ) (aux : B × S → ℂ) (p : Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let seed (pad : Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2)) ∘ nativeFourLiveCoordinates before
    let valid (r : Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (Key (3*n)) : ℂ)⁻¹ • (∑ pad : Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : Key (3*n), ∑ r : Reports n, if valid r then
      amplitudeDensity (nativeFourLiveResponse before after pattern step select msg G bad raw q *ᵥ
        (rootPad p (fun x : Word n × (B × S) => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2) ∘
          nativeFourLiveCoordinates after))
      else 0 := by
  intro seed valid
  let E := nativeFourLiveCoordinates (S := S) before
  let A := nativeFourLiveCoordinates (S := S) after
  let K := G.submatrix id E.symm
  let input (pad : Key (3*n)) :=
    let k := (distillationMixedKeySplit pattern).symm (p,pad)
    commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
  have hIn (pad : Key (3*n)) : G *ᵥ seed pad = K *ᵥ input pad :=
    (Matrix.submatrix_mulVec_equiv G (input pad) id E.symm).symm
  simp only [hIn]
  refine (nativeFourOriginalMixedResponse_physical_twirl pattern step select msg raw K V s hs bad children aux p
    hClean).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  split
  · let N := nativeFourMixedResidual pattern step select msg K bad raw q
    let χ := rootPad p (fun x : Word n × (B × S) => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2)
    change amplitudeDensity (N *ᵥ χ) = amplitudeDensity (N.submatrix id A *ᵥ (χ ∘ A))
    apply congrArg amplitudeDensity
    rw [Matrix.submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,Function.comp_id]
  · rfl

end QSampVerif.Distillation
