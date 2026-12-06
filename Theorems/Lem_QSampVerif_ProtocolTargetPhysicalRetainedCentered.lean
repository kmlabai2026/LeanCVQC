import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout
import Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- Combine the exact positive clean rows and both original exceptional histograms on the compiled output alphabet. -/
theorem targetPositiveReadouts_withExceptions {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (clean : I → Qubits C.outW.length → ℂ) (hCleanPos : ∀ i z, 0 ≤ clean i z)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass)
    (hClean : ∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ (clean i z).re = q*compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget i) :
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro compiled route Y
  choose q hq high hDecomp hHigh using hClean
  let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
  let coeff := ∑ i, weight i * q i
  let tail (z : Qubits C.outW.length) := ∑ i, weight i * high i z
  let auth (z : Qubits C.outW.length) := tail z + early z
  let decay := (2/3 : ℝ)^(3^v)
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hReal (i : I) (z : Qubits C.outW.length) : clean i z = ((q i * target z + high i z : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (hDecomp i z).2
    · exact (Complex.nonneg_iff.mp (hCleanPos i z)).2.symm
  have hPure (z : Qubits C.outW.length) : (∑ i, (weight i : ℂ) * clean i z) = ((coeff * target z + tail z : ℝ) : ℂ) := by
    simp only [hReal,coeff,tail,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,mul_add,← mul_assoc,
      Finset.sum_add_distrib]
  have hY : Y = (fun z => ((coeff * target z + prep z + auth z : ℝ) : ℂ)) ∘ route := by
    funext z
    change (∑ i, (weight i : ℂ) * clean i (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ) = _
    rw [hPure]
    simp only [Function.comp_apply,Complex.ofReal_add,auth]
    ring
  have hTail : (∑ z, tail z) ≤ decay * mass := by
    calc
      _ = ∑ i, weight i * (∑ z, high i z) := by
        simp only [tail,Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ i, weight i * (decay * budget i) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hHigh i) (hWeight i)
      _ = decay * (∑ i, weight i * budget i) := by simp only [mul_left_comm (weight _),← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by positivity)
  have hAuthPos (z : Qubits C.outW.length) : 0 ≤ auth z :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i) (hDecomp i z).1) (hEarlyPos z)
  have hAuth : (∑ z, auth z) ≤ ((M : ℝ)*decay)*mass := by
    have hChecksR : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    calc
      _ = (∑ z, tail z)+(∑ z, early z) := by simp only [auth,Finset.sum_add_distrib]
      _ ≤ decay*mass + (checks : ℝ)*decay*mass := add_le_add hTail hEarly
      _ = ((checks : ℝ)+1)*decay*mass := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChecksR (by positivity)) hMass
  rw [hY,show (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route from
    funext (fun z => congrArg Complex.ofReal (hLaw z)),centerAccepted_comp_equiv]
  exact factorizableNative_positive_bound J M (3^v) h mass coeff target (fun z => coeff*target z) prep auth
    (fun z => compiledTargetLaw_nonneg lam C (some (List.ofFn z))) (targetNativeCompiledReadout_sum lam C)
    (fun _ => rfl) hPrepPos hAuthPos hPrep hAuth

/-- Average the canonical physical target reader on the actual full target pad and order tapes after clean preparation. -/
theorem targetPhysicalRetainedReadout_centered_orderWeight {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : I → Transcript) (next : I → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : I → Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (w : I → Orders lam C → Equiv.Perm (Positions v) → ℝ) (hw : ∀ i o π, 0 ≤ w i o π) (hW : ∀ i o π, w i o π ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : Orders lam C) := (w i k.2.1 k.1 : ℂ) • amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) z
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro Secrets secret density clean compiled route Y
  have hDensity (i : I) (k : Secrets) (s : Orders lam C) : (density i k s).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr ⟨hw i k.2.1 k.1,rfl⟩)
  have hPos (i : I) (z : Qubits C.outW.length) : 0 ≤ clean i z := by
    unfold clean
    apply Finset.sum_nonneg
    intro k _
    have hSecret : 0 ≤ secret := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hSecret,rfl⟩)
      (targetPhysicalRetainedReadout_nonneg hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) (hDensity i k) z)
  apply targetPositiveReadouts_withExceptions weight hWeight clean hPos J checks M h budget mass hMass hChecks hBudget
    prep early hPrepPos hEarlyPos hPrep hEarly
  intro i
  obtain ⟨q,hq,high,hHigh,hDone⟩ := targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start
    (past i) (next i) hLen (G i) (aux i) record (budget i) (hLocal i) (w i) (hw i) (hW i)
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hDone⟩
  simpa only [clean,density,secret,Complex.re_sum,Complex.re_ofReal_mul] using (hHigh z).2

theorem targetPhysicalRetainedReadout_centered {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : I → Transcript) (next : I → Orders lam C → Transcript → Str)
    (hLen : start+Count lam C ≤ P.steps.length)
    (G : I → Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (w : I → Equiv.Perm (Positions v) → ℝ) (hw : ∀ i π, 0 ≤ w i π) (hW : ∀ i π, w i π ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : Orders lam C) := (w i k.1 : ℂ) • amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) z
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass :=
  targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record weight hWeight
    (fun i _ π => w i π) (fun i _ π => hw i π) (fun i _ π => hW i π) J checks M h budget mass
    hMass hChecks hBudget hLocal prep early hPrepPos hEarlyPos hPrep hEarly


end

end QSampVerif
