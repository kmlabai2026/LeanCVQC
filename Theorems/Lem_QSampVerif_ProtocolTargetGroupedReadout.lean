import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalAcceptedMass
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedPositiveOutput
import Theorems.Lem_QSampVerif_NativeQPIPFiniteReadout
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix ComplexOrder

/-- The independent original target permutation, hidden member order
and prepared packet masks used by the whole native output law. -/
abbrev TargetPhysicalSecrets (v lam : ℕ) (C : TargetCircuit) :=
  Equiv.Perm (Positions v) × ((TargetCCZIndex lam C × Fin 3) → Bool) × TargetPhysicalPadInput v lam C

/-- The uniform target weight in a grouped original readout is exactly
the nested independent target average used by the physical Pauli proof. -/
theorem targetPhysicalSecrets_uniform_sum {v lam : ℕ} {C : TargetCircuit}
    (f : TargetPhysicalSecrets v lam C → ℝ) :
    let T := (TargetCCZIndex lam C × Fin 3) → Bool
    (∑ k : TargetPhysicalSecrets v lam C, (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹ * f k) =
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card T : ℝ)⁻¹ * ∑ o : T,
      ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
        ∑ p : TargetPhysicalPadInput v lam C, f (π,o,p)) := by
  intro T
  change (∑ k : Equiv.Perm (Positions v) × T × TargetPhysicalPadInput v lam C, _ * f k) = _
  rw [← Finset.mul_sum,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun π o => ∑ p : TargetPhysicalPadInput v lam C, f (π,o,p))]
  simp only [← Finset.mul_sum,mul_inv_rev]
  ring

/-- The finite fixed-width decoder keeps exactly the same original
accepted outcome effect at each output string. -/
theorem targetNativeAcceptedOutput_decode {n : ℕ} (P : Prover)
    (next : Transcript → Str) (output : Transcript → Option Str) (start count : ℕ)
    (past : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits n) :
    nativeAcceptedOutput P next (fun tr => nativeOutputWord n (output tr)) start count past ρ z =
      nativeAcceptedOutput P next output start count past ρ (List.ofFn z) := by
  have hTest : (fun tr => decide (nativeOutputWord n (output tr) = some z)) =
      fun tr => decide (output tr = some (List.ofFn z)) := by
    funext tr
    simp only [nativeOutputWord_some,nativeOutputBits,Function.Embedding.coeFn_mk]
  change (adaptiveEffect P next _ start count past * ρ).trace = (adaptiveEffect P next _ start count past * ρ).trace
  rw [hTest]

private theorem targetPushSome_sum_atWidth (D : TargetCircuit) (n : ℕ) (h : n = D.outW.length) :
    ∑ z : Qubits n, D.pushSome (some (List.ofFn z)) = 1 := by
  subst n
  have hRow (z : Qubits D.outW.length) : D.pushSome (some (List.ofFn z)) = D.outputDist z := by
    change (∑ x : Qubits D.outW.length, if List.ofFn x = List.ofFn z then D.outputDist x else 0) = _
    simp only [List.ofFn_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [hRow,D.sum_outputDist]

/-- The compiled law is normalized on exactly the native target
output alphabet used by the original grouped finite readout. -/
theorem targetNativeCompiledReadout_sum (lam : ℕ) (C : TargetCircuit) :
    ∑ z : Qubits C.outW.length, compiledTargetLaw lam C (some (List.ofFn z)) = 1 := by
  rw [← compiledTargetCircuit_pushSome]
  exact targetPushSome_sum_atWidth (compiledTargetCircuit lam C) C.outW.length (List.length_map ..).symm

/-- Apply both positive mass budgets to the original grouped finite
output. The clean-row premise is the nested physical Born law of
`targetPhysicalAcceptedMass_decompose`, before finite decoding. -/
theorem targetNativeGroupedPositiveOutput_decompose {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → TargetPhysicalSecrets v lam C → Transcript → Str)
    (output : I → TargetPhysicalSecrets v lam C → Transcript → Option Str)
    (start count : ℕ) (past : I → TargetPhysicalSecrets v lam C → Transcript)
    (resource bad : I → TargetPhysicalSecrets v lam C → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef) (hBad : ∀ i k, (bad i k).PosSemidef)
    (budget : I → ℝ) (prepBudget totalInput : ℝ)
    (hBudget : ∑ i, weight i * budget i ≤ totalInput)
    (hPrep : ∑ i, weight i * ∑ k,
      (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹ * (bad i k).trace.re ≤ prepBudget) :
    let T := (TargetCCZIndex lam C × Fin 3) → Bool
    let born (i : I) (k : TargetPhysicalSecrets v lam C) (z : Qubits C.outW.length) :=
      (nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)).re
    let uniform (i : I) (z : Qubits C.outW.length) :=
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card T : ℝ)⁻¹ * ∑ o : T,
        ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
          ∑ p : TargetPhysicalPadInput v lam C, born i (π,o,p) z)
    let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
    let secret : ℝ := (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹
    let Y (z : Qubits C.outW.length) := ∑ i, (weight i : ℂ) * ∑ k,
      (secret : ℂ) *
        nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k + bad i k) (List.ofFn z)
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform i z = q * target z + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v) * budget i) →
    (∃ q : ℝ, 0 ≤ q ∧ ∃ prep auth : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ prep z ∧ 0 ≤ auth z ∧ Y z = ((q * target z + prep z + auth z : ℝ) : ℂ)) ∧
      (∑ z, prep z) ≤ prepBudget ∧ (∑ z, auth z) ≤ (2/3 : ℝ)^(3^v) * totalInput) ∧
    acceptedL1 (centerAccepted (fun z => (target z : ℂ)) Y) ≤ 2 * (prepBudget + (2/3 : ℝ)^(3^v) * totalInput) := by
  intro T born uniform target secret Y hClean
  let secretWeight (_ : TargetPhysicalSecrets v lam C) := secret
  let authBudget (i : I) := (2/3 : ℝ)^(3^v) * budget i
  let decode (i : I) (k : TargetPhysicalSecrets v lam C) (tr : Transcript) :=
    nativeOutputWord C.outW.length (output i k tr)
  have hAuth : ∑ i, weight i * authBudget i ≤ (2/3 : ℝ)^(3^v) * totalInput := by
    calc
      _ = (2/3 : ℝ)^(3^v) * ∑ i, weight i * budget i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => mul_left_comm ..)
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by positivity)
  have hRead (i : I) (k : TargetPhysicalSecrets v lam C) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
      (z : Qubits C.outW.length) :
      nativeAcceptedOutput P (next i k) (decode i k) start count (past i k) ρ z =
        nativeAcceptedOutput P (next i k) (output i k) start count (past i k) ρ (List.ofFn z) :=
    targetNativeAcceptedOutput_decode P (next i k) (output i k) start count (past i k) ρ z
  have hLaw (i : I) (z : Qubits C.outW.length) :
      (∑ k, secretWeight k *
        (nativeAcceptedOutput P (next i k) (decode i k) start count (past i k) (resource i k) z).re) = uniform i z := by
    simp only [hRead]
    exact targetPhysicalSecrets_uniform_sum (fun k => born i k z)
  have h := nativeGroupedPositiveOutput_decompose P weight secretWeight hWeight (fun _ => by
    dsimp [secretWeight,secret]
    positivity) next decode start count past resource bad hResource hBad
    target (fun z => compiledTargetLaw_nonneg lam C (some (List.ofFn z))) (targetNativeCompiledReadout_sum lam C)
    authBudget prepBudget ((2/3 : ℝ)^(3^v) * totalInput) hAuth hPrep
  simpa only [Y,secretWeight,hRead] using h (by simpa only [hLaw] using hClean)


end QSampVerif
