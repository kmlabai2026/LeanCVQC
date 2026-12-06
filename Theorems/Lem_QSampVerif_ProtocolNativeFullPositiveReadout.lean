import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout
import Theorems.Lem_QSampVerif_NativeFactorizableAcceptance
import Theorems.Lem_QSampVerif_ProtocolNativeSoundnessDecay
import Theorems.Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Relabeling the finite output alphabet preserves the centered accepted mass. -/
theorem centerAccepted_comp_equiv {O W : Type*} [Fintype O] [Fintype W]
    (e : O ≃ W) (target output : W → ℂ) :
    acceptedL1 (centerAccepted (target ∘ e) (output ∘ e)) = acceptedL1 (centerAccepted target output) := by
  have hSum : (∑ i : O, (output ∘ e) i) = ∑ i : W, output i := e.sum_comp output
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [hSum]
  exact e.sum_comp fun i => ‖output i-(∑ j, output j)*target i‖

/-- The original accepted positive output retains both exceptional
contributions before the target readout. The actual checked-bit budget
includes the preparation prefix and the checked target suffix. -/
theorem targetNativeFullPositiveReadout_centered {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → TargetPhysicalSecrets v lam C → Transcript → Str)
    (output : I → TargetPhysicalSecrets v lam C → Transcript → Option Str)
    (start count : ℕ) (past : I → TargetPhysicalSecrets v lam C → Transcript)
    (resource prep early : I → TargetPhysicalSecrets v lam C → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef)
    (hPrepPositive : ∀ i k, (prep i k).PosSemidef) (hEarlyPositive : ∀ i k, (early i k).PosSemidef)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass) :
    let secret := (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹
    let decay := (2/3 : ℝ)^(3^v)
    let prepBudget := (2*J*Real.exp (-h/16))*mass
    let earlyBudget := (checks : ℝ)*decay*mass
    (∑ i, weight i * ∑ k, secret*(prep i k).trace.re) ≤ prepBudget →
    (∑ i, weight i * ∑ k, secret*(early i k).trace.re) ≤ earlyBudget →
    let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k, secret *
      (nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)).re
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ clean i z = q*target z + high z) ∧ (∑ z, high z) ≤ decay*budget i) →
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
      nativeAcceptedOutput P (next i k) (output i k) start count (past i k)
        (resource i k + prep i k + early i k) (List.ofFn (route z))
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro secret decay prepBudget earlyBudget hPrepare hEarly target clean hClean compiled route Y
  let bad (i : I) (k : TargetPhysicalSecrets v lam C) := prep i k + early i k
  have hBad (i : I) (k : TargetPhysicalSecrets v lam C) : (bad i k).PosSemidef :=
    (hPrepPositive i k).add (hEarlyPositive i k)
  have hBadTrace : (∑ i, weight i * ∑ k, secret * (bad i k).trace.re) ≤ prepBudget+earlyBudget := by
    simpa only [bad,Matrix.trace_add,Complex.add_re,mul_add,Finset.sum_add_distrib] using add_le_add hPrepare hEarly
  have hCentered := (targetNativeGroupedPositiveOutput_decompose P weight hWeight next output start count past
    resource bad hResource hBad budget (prepBudget+earlyBudget) mass hBudget hBadTrace (by
      intro i
      obtain ⟨q,hq,high,hHigh,hBound⟩ := hClean i
      refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBound⟩
      exact (targetPhysicalSecrets_uniform_sum (fun k =>
        (nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)).re)).symm.trans
        (hHigh z).2)).2
  let out (z : Qubits C.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
    nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k + bad i k) (List.ofFn z)
  have hY : Y = out ∘ route := by
    funext z
    simp only [Y,out,Function.comp_apply,bad,add_assoc]
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hTarget : (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route :=
    funext fun z => congrArg Complex.ofReal (hLaw z)
  rw [hY,hTarget,centerAccepted_comp_equiv]
  have hRest : earlyBudget+decay*mass ≤ (M : ℝ)*decay*mass := by
    have hNat : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    have hDecay : 0 ≤ decay := by unfold decay; positivity
    simpa only [earlyBudget,add_mul,one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNat hDecay) hMass
  calc
    _ ≤ 2*(prepBudget+earlyBudget+decay*mass) := hCentered
    _ ≤ 2*(prepBudget+(M : ℝ)*decay*mass) := by
      rw [add_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hRest) (by norm_num)
    _ = _ := by unfold prepBudget nativeFactorizableError decay; ring

/-- The exceptional preparation and earlier authentication outputs can
be bounded on their own original histories. Only the surviving clean
resources need the target's full independent secret average. -/
theorem targetNativePositiveReadout_withExceptions {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → TargetPhysicalSecrets v lam C → Transcript → Str)
    (output : I → TargetPhysicalSecrets v lam C → Transcript → Option Str)
    (start count : ℕ) (past : I → TargetPhysicalSecrets v lam C → Transcript)
    (resource : I → TargetPhysicalSecrets v lam C → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z) :
    let secret := (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹
    let decay := (2/3 : ℝ)^(3^v)
    let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
    let accepted (i : I) (k : TargetPhysicalSecrets v lam C) (z : Qubits C.outW.length) :=
      nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)
    (∑ z, prep z) ≤ (2*J*Real.exp (-h/16))*mass →
    (∑ z, early z) ≤ (checks : ℝ)*decay*mass →
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ (∑ k, secret*(accepted i k z).re) = q*target z + high z) ∧
      (∑ z, high z) ≤ decay*budget i) →
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
      accepted i k (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro secret decay target accepted hPrep hEarly hClean compiled route Y
  let clean (z : Qubits C.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) * accepted i k z
  let bad (_ : I) (_ : TargetPhysicalSecrets v lam C) : Matrix (Qubits P.n) (Qubits P.n) ℂ := 0
  obtain ⟨⟨q,hq,zeroPart,high,hPart,hZero,hHigh⟩,_⟩ :=
    targetNativeGroupedPositiveOutput_decompose P weight hWeight next output start count past resource bad
      hResource (fun _ _ => Matrix.PosSemidef.zero) budget 0 mass hBudget
      (by simp [bad]) (by
        intro i
        obtain ⟨g,hg,tail,hLaw,hMassTail⟩ := hClean i
        refine ⟨g,hg,tail,fun z => ⟨(hLaw z).1,?_⟩,hMassTail⟩
        exact (targetPhysicalSecrets_uniform_sum (fun k => (accepted i k z).re)).symm.trans (hLaw z).2)
  have hCleanLaw (z : Qubits C.outW.length) :
      clean z = ((q*target z + zeroPart z + high z : ℝ) : ℂ) := by
    simpa only [clean,accepted,bad,add_zero] using (hPart z).2.2
  let auth (z : Qubits C.outW.length) := zeroPart z + high z + early z
  have hAuthPos (z : Qubits C.outW.length) : 0 ≤ auth z :=
    add_nonneg (add_nonneg (hPart z).1 (hPart z).2.1) (hEarlyPos z)
  have hAuth : (∑ z, auth z) ≤ ((M : ℝ)*decay)*mass := by
    have hChecksR : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    have hDecay : 0 ≤ decay := by unfold decay; positivity
    calc
      _ = (∑ z, zeroPart z)+(∑ z, high z)+(∑ z, early z) := by simp only [auth,Finset.sum_add_distrib]
      _ ≤ 0+decay*mass+(checks : ℝ)*decay*mass := add_le_add (add_le_add hZero hHigh) hEarly
      _ = ((checks : ℝ)+1)*decay*mass := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChecksR hDecay) hMass
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hY : Y = (fun z => ((q*target z + prep z + auth z : ℝ) : ℂ)) ∘ route := by
    funext z
    change clean (route z)+(prep (route z) : ℂ)+(early (route z) : ℂ) = _
    rw [hCleanLaw]
    simp only [Function.comp_apply,auth,Complex.ofReal_add]
    ring
  rw [hY,show (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route from
    funext (fun z => congrArg Complex.ofReal (hLaw z)),centerAccepted_comp_equiv]
  exact factorizableNative_positive_bound J M (3^v) h mass q target (fun z => q*target z) prep auth
    (fun z => compiledTargetLaw_nonneg lam C (some (List.ofFn z))) (targetNativeCompiledReadout_sum lam C)
    (fun _ => rfl) hPrepPos hAuthPos hPrep hAuth

/-- A nonempty accepted output reserves at least one checked target bit
beyond all original preparation clock slots. -/
theorem protocolNativeCheckedBitCap_coversPreparation (lam : ℕ) (C : TargetCircuit)
    (hOut : 0 < C.outW.length) :
    protocolThroughCCZRounds lam C * protocolFourReportSlots lam C+1 ≤ protocolNativeCheckedBitCap lam C := by
  have hRead : 1 ≤ (targetReadRounds lam C).length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
    omega
  have hWidth : 1 ≤ protocolFourReportSlots lam C := by
    have hPos : 0 < protocolFourReportSlots lam C := by unfold protocolFourReportSlots; positivity
    omega
  rw [protocolNativeCheckedBitCap,protocolThroughTargetRounds,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul hRead hWidth) _

/-- With no output wires the compiled law consists of a single word,
so centering annihilates every signed accepted output. -/
theorem nativeCompiledCentered_zeroWidth (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.length = 0)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) = 0 := by
  let compiled := compiledTargetCircuit lam C
  have hWidth : compiled.outW.length = 0 := (List.length_map ..).trans hOut
  have hEmpty (i : Fin compiled.outW.length) : False := by have := i.isLt; omega
  let z : Qubits compiled.outW.length := fun i => (hEmpty i).elim
  have hEqual (s : Qubits compiled.outW.length) : s = z := funext fun i => (hEmpty i).elim
  have hSum {R : Type} [AddCommMonoid R] (f : Qubits compiled.outW.length → R) : (∑ s, f s) = f z :=
    Finset.sum_eq_single z (fun s _ hs => (hs (hEqual s)).elim) (fun hz => (hz (Finset.mem_univ z)).elim)
  have hLaw : compiled.outputDist z = 1 := (hSum compiled.outputDist).symm.trans compiled.sum_outputDist
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  change (∑ s : Qubits compiled.outW.length, ‖Y s-(∑ y, Y y)*(compiled.outputDist s : ℂ)‖) = 0
  rw [hSum (fun s => ‖Y s-(∑ y, Y y)*(compiled.outputDist s : ℂ)‖),hSum Y,hLaw]
  simp

end QSampVerif
