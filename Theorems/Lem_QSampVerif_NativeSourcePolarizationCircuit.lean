import Theorems.Lem_QSampVerif_NativeCircuitInterference
import Theorems.Lem_QSampVerif_NativeSourceSwitchBudget

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 850000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

private def polarizationPhase (n : ℕ) (z : Fin 4) : Layered (n+1) :=
  singletonLayers [List.replicate z.val (.s 0)]

private def polarizationRawCircuit {n : ℕ} (a b : Layered n) (z : Fin 4) : Layered (n+1+1) :=
  Steane.embedCircuit (coreWire (n+1) 1) [[.h 0]] ++ nativeCircuitChoice a b ++
    Steane.embedCircuit (coreWire (n+1) 1) (polarizationPhase n z ++ [[.h 0]])

/-- A native realization of the phase-weighted sum of two circuits on a
common live register. Its zero postselection uses a single control and
one common scratch wire. -/
def nativeSourcePolarizationCircuit {n : ℕ} (a b : Layered n) (z : Fin 4) : Layered (n+1+1) :=
  singletonLayers [(polarizationRawCircuit a b z).flatten]

/-- The postselection readout wire. The other new wire returns to zero. -/
def sourcePolarizationControl (n : ℕ) : Fin (n+1+1) := coreWire (n+1) 1 0

theorem nativeSourcePolarizationCircuit_valid {n : ℕ} (a b : Layered n) (z : Fin 4) :
    ∀ l ∈ nativeSourcePolarizationCircuit a b z, LayerOk l := singletonLayers_layerOk _

theorem nativeSourcePolarizationCircuit_numInstr_le {n : ℕ} (a b : Layered n) (z : Fin 4) :
    numInstr (nativeSourcePolarizationCircuit a b z) ≤ 75 * (numInstr a + numInstr b) + 7 := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u + numInstr v := by simp [numInstr]
  have hFlat {m : ℕ} (u : Layered m) : u.flatten.length = numInstr u := by simp [numInstr,List.length_flatten]
  have hChoice := nativeCircuitChoice_numInstr_le a b
  have hZ := z.isLt
  rw [nativeSourcePolarizationCircuit,singletonLayers_numInstr]
  change (polarizationRawCircuit a b z).flatten.length ≤ _
  simp only [hFlat,polarizationRawCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,
    polarizationPhase,singletonLayers_numInstr]
  have hOne : numInstr ([[.h 0]] : Layered (n+1)) = 1 := rfl
  have hRep : numInstr [List.replicate z.val (Instr.s (0 : Fin (n+1)))] = z.val := by
    simp [numInstr]
  rw [hOne,hRep]
  omega

private theorem phase_polarization_run {n : ℕ} (z : Fin 4) (ψ : QState (n+1)) (u : Bool) (x : Qubits n) :
    runLayered (polarizationPhase n z) ψ (controlCons u x) = (if u then zPhase z else 1) * ψ (controlCons u x) := by
  rw [polarizationPhase,singletonLayers_run]
  change runLayer (List.replicate z.val (Instr.s (0 : Fin (n+1)))) ψ (controlCons u x) = _
  rw [repeatedOneWire (.s 0) sMat 0 rfl]
  have hDiag : sMat = Matrix.diagonal (fun b : Bool => if b then Complex.I else 1) := by
    ext p q
    cases p <;> cases q <;> simp [sMat]
  have h0 : controlCons u x 0 = u := rfl
  have hx : Function.update (controlCons u x) 0 u = controlCons u x := by
    exact Function.update_eq_self 0 (controlCons u x)
  rw [hDiag,Matrix.diagonal_pow]
  cases u <;> simp [apply1,h0,hx,zPhase]

private noncomputable def polarizationScale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem polarizationScale_sq : polarizationScale ^ 2 = (2⁻¹ : ℂ) := by
  unfold polarizationScale
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The zero-control amplitude is exactly `(A+zB)ψ/2` for arbitrary
live amplitudes, including external quantum references. The scratch
wire is zero in the returned `choiceFresh` state. -/
theorem nativeSourcePolarizationCircuit_run {n : ℕ} (a b : Layered n) (z : Fin 4) (ψ : QState n) :
    ∃ φ : QState (n+1),
      runLayered (nativeSourcePolarizationCircuit a b z) (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ x : Qubits n, φ (controlCons false x) =
        (2⁻¹ : ℂ) * (runLayered a ψ x + zPhase z * runLayered b ψ x) := by
  let θ := runLayered [[Instr.h (0 : Fin (n+1))]] (zeroControlInput ψ)
  let selected : QState (n+1) := fun u => runLayered (if u 0 then b else a)
    (fun x => θ (controlCons (u 0) x)) (Fin.tail u)
  let phase := runLayered (polarizationPhase n z) selected
  let φ := runLayered [[Instr.h (0 : Fin (n+1))]] phase
  have hApp {m : ℕ} (p q : Layered m) (v : QState m) : runLayered (p++q) v = runLayered q (runLayered p v) :=
    List.foldl_append
  refine ⟨φ, ?_, ?_⟩
  · rw [nativeSourcePolarizationCircuit,singletonLayers_run]
    change runLayer (polarizationRawCircuit a b z).flatten _ = _
    rw [← runLayered_eq_runLayer_flatten]
    simp only [polarizationRawCircuit,hApp,choiceFresh,withPacket_embed]
    change runLayered (Steane.embedCircuit (coreWire (n+1) 1) (polarizationPhase n z ++ [[.h 0]]))
      (runLayered (nativeCircuitChoice a b) (choiceFresh θ)) = choiceFresh φ
    rw [nativeCircuitChoice_run]
    change runLayered (Steane.embedCircuit (coreWire (n+1) 1) (polarizationPhase n z ++ [[.h 0]]))
      (withPacket selected (fun _ => false)) = _
    rw [withPacket_embed,hApp]
    rfl
  · intro x
    have hPulse (u : Bool) : (fun y => θ (controlCons u y)) = polarizationScale • ψ := by
      funext y
      change runLayered [[Instr.h 0]] (zeroControlInput ψ) (controlCons u y) = _
      rw [controlHadamard_run]
      cases u <;> simp [hadamard,zeroControlInput,controlCons,polarizationScale,Pi.smul_apply,smul_eq_mul]
    have hSelect (u : Bool) (y : Qubits n) : selected (controlCons u y) =
        polarizationScale * runLayered (if u then b else a) ψ y := by
      change runLayered (if u then b else a) (fun x => θ (controlCons u x)) y = _
      rw [hPulse,Steane.runLayered_smul]
      rfl
    change runLayered [[Instr.h 0]] phase (controlCons false x) = _
    rw [controlHadamard_run,Fintype.sum_bool]
    simp only [phase,phase_polarization_run,hSelect,Bool.false_eq_true,if_false,if_true,one_mul]
    have hf : hadamard false false = polarizationScale := by simp [hadamard,polarizationScale]
    have ht : hadamard false true = polarizationScale := by simp [hadamard,polarizationScale]
    rw [hf,ht]
    linear_combination (runLayered a ψ x + zPhase z * runLayered b ψ x) * polarizationScale_sq

end QSampVerif
