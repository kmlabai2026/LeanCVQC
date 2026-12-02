import Theorems.Lem_QSampVerif_NativeCircuitAdjoint
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem x_apply_update {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases h : x i <;> simp [Instr.apply, apply1, xMat, h]

private theorem xWord_run {n : ℕ} (w : List (Fin n)) (hw : w.Nodup) (ψ : QState n) :
    runLayer (w.map Instr.x) ψ = fun x => ψ (fun j => xor (x j) (decide (j ∈ w))) := by
  induction w generalizing ψ with
  | nil =>
    funext x
    simp [runLayer]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hw
    change runLayer (w.map Instr.x) ((Instr.x i).apply ψ) = _
    rw [ih hw]
    funext x
    rw [x_apply_update]
    apply congrArg ψ
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp only [Function.update_of_ne hji, List.mem_cons, hji, false_or]

/-- A fixed classical message can be loaded by a singleton layer for each occupied
wire of its exact XOR mask. The original report is left unmeasured. -/
def RoundStep.nativeResponse {n : ℕ} (s : RoundStep n) (m : Str) : Layered n :=
  let writes := (List.finRange n).filter (xmask s.inW (padEnc m))
  singletonLayers ([writes.map Instr.x] ++ s.circ)

private theorem runLayered_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

theorem RoundStep.nativeResponse_run {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    runLayered (s.nativeResponse m) ψ = s.responseMatrix m *ᵥ ψ := by
  let writes := (List.finRange n).filter (xmask s.inW (padEnc m))
  change runLayered (singletonLayers ([writes.map Instr.x] ++ s.circ)) ψ = _
  rw [singletonLayers_run, runLayered_append, s.responseMatrix_mulVec]
  change runLayered s.circ (runLayer (writes.map Instr.x) ψ) = _
  rw [xWord_run writes ((List.nodup_finRange n).filter _)]
  congr 1
  funext x
  congr 1
  funext j
  have h : decide (j ∈ writes) = xmask s.inW (padEnc m) j := by
    simp [writes]
  rw [h]

theorem RoundStep.nativeResponse_layerOk {n : ℕ} (s : RoundStep n) (m : Str) :
    ∀ l ∈ s.nativeResponse m, LayerOk l := singletonLayers_layerOk _

theorem RoundStep.nativeResponse_numInstr_le {n : ℕ} (s : RoundStep n) (m : Str) :
    numInstr (s.nativeResponse m) ≤ n + numInstr s.circ := by
  rw [RoundStep.nativeResponse, singletonLayers_numInstr]
  simp only [List.singleton_append, numInstr, List.map_cons, List.sum_cons, List.length_map]
  calc
    _ ≤ (List.finRange n).length + (s.circ.map List.length).sum := by
      exact Nat.add_le_add_right (List.length_filter_le _ _) _
    _ = _ := by simp

/-- The inverse emitted in the same native gate set acts as the adjoint on an
arbitrary vector. The formula includes the exact original classical-bit loading. -/
theorem RoundStep.nativeResponse_inverse {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    runLayered (inverseNativeCircuit (s.nativeResponse m)) ψ = (s.responseMatrix m)ᴴ *ᵥ ψ := by
  let U := s.responseMatrix m
  have hUnit : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  have hRun : runLayered (s.nativeResponse m) (Uᴴ *ᵥ ψ) = ψ := by
    rw [s.nativeResponse_run, Matrix.mulVec_mulVec, hUnit, Matrix.one_mulVec]
  calc
    _ = runLayered (inverseNativeCircuit (s.nativeResponse m))
        (runLayered (s.nativeResponse m) (Uᴴ *ᵥ ψ)) := congrArg (runLayered _) hRun.symm
    _ = _ := inverseNativeCircuit_run _ _

end QSampVerif
