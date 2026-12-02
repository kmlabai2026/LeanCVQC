import Theorems.Lem_QSampVerif_CCZUseHonestChronology

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Matrix

private noncomputable def useGateLinear (i : Instr 6) : QState 6 →ₗ[ℂ] QState 6 where
  toFun := i.apply
  map_add' f g := by
    funext x
    cases i <;> simp [Instr.apply, apply1, cnotState, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext x
    cases i <;> simp [Instr.apply, apply1, cnotState, Pi.smul_apply, smul_eq_mul] <;> ring

private def useProjectLinear (i : Fin 6) (b : Bool) : QState 6 →ₗ[ℂ] QState 6 where
  toFun f := fun x => if x i = b then f x else 0
  map_add' f g := by funext x; by_cases h : x i = b <;> simp [h]
  map_smul' c f := by funext x; by_cases h : x i = b <;> simp [h]

private noncomputable def nativeInstructionLinear (t : Reports) : NativeUseInstruction → QState 6 →ₗ[ℂ] QState 6
  | .cnot i j h => useGateLinear (.cnot i j h)
  | .hadamard i _ => useGateLinear (.h i)
  | .measure i .x j => (useProjectLinear i (useDecodedBit t j)).comp (useGateLinear (.h i))
  | .measure i .z j => useProjectLinear i (useDecodedBit t j)
  | .controlledCNOT _ i j h r =>
    if useDecodedBit t r then useGateLinear (.cnot i j h) else LinearMap.id
  | .pauli i x z r =>
    let X := if x && useDecodedBit t r then useGateLinear (.x i) else LinearMap.id
    let Z := if z && useDecodedBit t r then (useGateLinear (.s i)).comp (useGateLinear (.s i)) else LinearMap.id
    Z.comp X

private theorem nativeInstructionLinear_apply (t : Reports) (op : NativeUseInstruction) (f : QState 6) :
    nativeInstructionLinear t op f = op.apply t f := by
  cases op with
  | cnot i j h => rfl
  | hadamard i g => rfl
  | measure i basis r => cases basis <;> rfl
  | controlledCNOT g i j h r =>
    cases hr : useDecodedBit t r <;> simp [nativeInstructionLinear, NativeUseInstruction.apply, hr, useGateLinear]
  | pauli i x z r =>
    by_cases hx : x && useDecodedBit t r <;> by_cases hz : z && useDecodedBit t r <;>
      simp [nativeInstructionLinear, NativeUseInstruction.apply, hx, hz, useGateLinear]

private noncomputable def nativeUseLinear (t : Reports) : QState 6 →ₗ[ℂ] QState 6 :=
  nativeUseInstructions.foldl (fun g op => (nativeInstructionLinear t op).comp g) LinearMap.id

private theorem foldNativeLinear_apply (t : Reports) (ops : List NativeUseInstruction)
    (g : QState 6 →ₗ[ℂ] QState 6) (f : QState 6) :
    (ops.foldl (fun g op => (nativeInstructionLinear t op).comp g) g) f =
      ops.foldl (fun g op => op.apply t g) (g f) := by
  induction ops generalizing g with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons, ih, LinearMap.comp_apply, nativeInstructionLinear_apply]

private theorem nativeUseLinear_apply (t : Reports) (f : QState 6) :
    nativeUseLinear t f = nativeUseInstructions.foldl (fun g op => op.apply t g) f :=
  foldNativeLinear_apply t nativeUseInstructions LinearMap.id f

private theorem nativeUseLinear_onReal {Ref : Type*} (t : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    nativeUseLinear t (fun y => ((magicState (y 0,y 1,y 2) * ψ (y 3,y 4,y 5) r : ℝ) : ℂ))
      ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] =
        ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0,x 1,x 2) r : ℝ) : ℂ) := by
  rw [nativeUseLinear_apply]
  exact (nativeUseInstructions_apply t ψ x r).trans (nativeChronologicalUse_eq t ψ x r)

/-- The literal compiled injection also performs exact CCZ on arbitrary
complex logical amplitudes and an arbitrary coherent reference. -/
theorem nativeUseInstructions_apply_complex {Ref : Type*} (t : Reports) (ψ : Bits → Ref → ℂ)
    (x : Qubits 3) (r : Ref) :
    (nativeUseInstructions.foldl (fun g op => op.apply t g)
      (fun y => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) r))
      ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] =
        ((branchScale * sign (x 0 && x 1 && x 2) : ℝ) : ℂ) * ψ (x 0,x 1,x 2) r := by
  rw [← nativeUseLinear_apply]
  let ψR := fun b r => (ψ b r).re
  let ψI := fun b r => (ψ b r).im
  let fR : QState 6 := fun y => ((magicState (y 0,y 1,y 2) * ψR (y 3,y 4,y 5) r : ℝ) : ℂ)
  let fI : QState 6 := fun y => ((magicState (y 0,y 1,y 2) * ψI (y 3,y 4,y 5) r : ℝ) : ℂ)
  have h : (fun y : Qubits 6 => (magicState (y 0,y 1,y 2) : ℂ) * ψ (y 3,y 4,y 5) r) =
      fR + Complex.I • fI := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fR, fI, ψR, ψI, Complex.ofReal_mul]
    nth_rw 1 [← Complex.re_add_im (ψ (y 3,y 4,y 5) r)]
    ring
  have hR := nativeUseLinear_onReal t ψR x r
  have hI := nativeUseLinear_onReal t ψI x r
  change nativeUseLinear t fR ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] = _ at hR
  change nativeUseLinear t fI ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] = _ at hI
  rw [h, map_add, map_smul, Pi.add_apply, Pi.smul_apply, hR, hI]
  simp only [smul_eq_mul, Complex.ofReal_mul, ψR, ψI]
  let a := ψ (x 0,x 1,x 2) r
  calc
    _ = (branchScale : ℂ) * (sign (x 0 && x 1 && x 2) : ℂ) * ((a.re : ℂ) + a.im * Complex.I) := by
      dsimp only [a]
      ring
    _ = _ := by rw [Complex.re_add_im]

end QSampVerif.CCZInjection
