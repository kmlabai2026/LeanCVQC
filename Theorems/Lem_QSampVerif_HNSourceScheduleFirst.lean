import Theorems.Lem_QSampVerif_HNSourceSchedule
import Theorems.Lem_QSampVerif_HonestSourceEvalFactorization

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeRoundSerializer
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The first response has not used any of the fresh suffix wires. -/
def freshSuffix (d : RoundBounds) (capacity : ℕ) (x : Qubits (scheduleWidth A d capacity)) : Prop :=
  ∀ j : Fin (secondCoreWidth capacity), x (Fin.natAdd (d.width A) j) = false

private theorem zeroState_firstFiber (d : RoundBounds) (capacity : ℕ)
    (x : Qubits (scheduleWidth A d capacity)) (y : Qubits (d.width A)) :
    zeroState (scheduleWidth A d capacity) (Steane.replaceBits (firstBank A d capacity) x y) =
      if freshSuffix A d capacity x then zeroState (d.width A) y else 0 := by
  let e := firstBank A d capacity
  have hOutside (j : Fin (secondCoreWidth capacity)) : ¬ ∃ i, e i = Fin.natAdd (d.width A) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val = d.width A + j.val at hv
    have hi := i.isLt
    omega
  have h :
      Steane.replaceBits e x y = (fun _ => false) ↔ freshSuffix A d capacity x ∧ y = (fun _ => false) := by
    constructor
    · intro hz
      constructor
      · intro j
        have he := congrFun hz (Fin.natAdd (d.width A) j)
        rwa [Steane.replaceBits_outside _ _ _ _ (hOutside j)] at he
      · funext i
        have he := congrFun hz (e i)
        rwa [Steane.replaceBits_inside] at he
    · rintro ⟨hf, hy⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change Steane.replaceBits e x y (e j) = false
        rw [Steane.replaceBits_inside, hy]
      · rw [Steane.replaceBits_outside _ _ _ _ (hOutside j)]
        exact hf j
  unfold zeroState
  rw [if_congr h rfl rfl]
  by_cases hs : freshSuffix A d capacity x <;> simp [hs]

/-- Attaching the first circuit preserves exactly its amplitudes on the zero
suffix, leaving all other sectors at zero. -/
theorem attachedFirst_unprojected (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (x : Qubits (scheduleWidth A d capacity)) :
    let P := attachedFirst A d capacity
    runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (scheduleWidth A d capacity))) x =
      if freshSuffix A d capacity x then
        runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A)))
          (x ∘ firstBank A d capacity)
      else 0 := by
  let e := firstBank A d capacity
  change runLayered (singletonLayers (Steane.embedCircuit e (d.firstStep A).circ))
    (loadX ((d.firstStep A).inW.map e) (padEnc packet) (zeroState (scheduleWidth A d capacity))) x = _
  rw [singletonLayers_run, Steane.runEmbedded_apply, loadX_embedded]
  have hFiber := funext (zeroState_firstFiber A d capacity x)
  rw [show (fun y => zeroState (scheduleWidth A d capacity) (Steane.replaceBits e x y)) = _ from hFiber]
  by_cases h : freshSuffix A d capacity x
  · rw [if_pos h]
    simp only [h, if_true]
    rfl
  · simp only [h, if_false]
    rw [show loadX (d.firstStep A).inW (padEnc packet) (fun _ => 0) = (fun _ => 0) from rfl,
      Steane.runLayered_zero]

theorem attachedFirst_reportLength (d : RoundBounds) (capacity : ℕ) :
    (attachedFirst A d capacity).outW.length = d.pipeline.reports := by
  simp [attachedFirst, RoundBounds.firstStep]

/-- Relabel the physical first report by the exact ordinal slots of the
padded report bank. -/
def firstReportEquiv (d : RoundBounds) (capacity : ℕ) :
    Qubits (attachedFirst A d capacity).outW.length ≃ Qubits d.pipeline.reports where
  toFun a := a ∘ Fin.cast (attachedFirst_reportLength A d capacity).symm
  invFun a := a ∘ Fin.cast (attachedFirst_reportLength A d capacity)
  left_inv a := by funext i; rfl
  right_inv a := by funext i; rfl

theorem firstReportEquiv_list (d : RoundBounds) (capacity : ℕ)
    (a : Qubits (attachedFirst A d capacity).outW.length) :
    List.ofFn (firstReportEquiv A d capacity a) = List.ofFn a := by
  apply List.ext_getElem
  · simp [attachedFirst_reportLength A d capacity]
  · intro i hi hj
    simp only [List.getElem_ofFn]
    rfl

private theorem firstReport_slot (d : RoundBounds) (capacity : ℕ)
    (i : Fin (attachedFirst A d capacity).outW.length) :
    (attachedFirst A d capacity).outW.get i =
      firstBank A d capacity (d.reportWires A (Fin.cast (attachedFirst_reportLength A d capacity) i)) := by
  change ((List.ofFn (d.reportWires A)).map (firstBank A d capacity))[i.val]'(by
    simpa [attachedFirst_reportLength A d capacity] using i.isLt) = _
  rw [List.getElem_map, List.getElem_ofFn]
  rfl

theorem afterFirstReport_amplitude (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity)) :
    afterFirstReport A d capacity packet a x =
      if freshSuffix A d capacity x ∧
          (x ∘ firstBank A d capacity) ∘ d.reportWires A = firstReportEquiv A d capacity a then
        runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A)))
          (x ∘ firstBank A d capacity)
      else 0 := by
  let P := attachedFirst A d capacity
  have hProjection :
      (∀ j : Fin P.outW.length, x (P.outW.get j) = a j) ↔
        (x ∘ firstBank A d capacity) ∘ d.reportWires A = firstReportEquiv A d capacity a := by
    constructor
    · intro h
      funext i
      have he := h (Fin.cast (attachedFirst_reportLength A d capacity).symm i)
      rw [firstReport_slot] at he
      exact he
    · intro h i
      rw [firstReport_slot]
      exact congrFun h (Fin.cast (attachedFirst_reportLength A d capacity) i)
  unfold afterFirstReport project
  rw [if_congr hProjection rfl rfl, attachedFirst_unprojected A d capacity packet]
  by_cases hS : freshSuffix A d capacity x <;>
    by_cases hR : (x ∘ firstBank A d capacity) ∘ d.reportWires A = firstReportEquiv A d capacity a <;>
    simp [hS, hR]

end

end QSampVerif.HNTest.NativeMeasurement
