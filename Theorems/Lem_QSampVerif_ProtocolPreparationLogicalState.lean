import Theorems.Lem_QSampVerif_ProtocolPreparationReset
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Classical

noncomputable section

/-- An embedded unitary acts on the selected factors of a wire product,
keeping the exact original spectator amplitudes. -/
theorem runEmbedded_wireProduct {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (ket : Fin m → Bool → ℂ) (x : Qubits m) :
    runLayered (Steane.embedCircuit e c) (wireProduct ket) x =
      runLayered c (wireProduct (ket ∘ e)) (x ∘ e) * ∏ j : {i : Fin m // i ∉ Set.range e}, ket j.val (x j.val) := by
  let untouched := ∏ j : {i : Fin m // i ∉ Set.range e}, ket j.val (x j.val)
  have hFiber (y : Qubits n) : wireProduct ket (Steane.replaceBits e x y) = untouched • wireProduct (ket ∘ e) y := by
    let f (j : Fin m) := ket j (Steane.replaceBits e x y j)
    have hOn (j : Fin n) : f (e j) = ket (e j) (y j) := by
      unfold f
      rw [Steane.replaceBits_inside]
    have hOff (j : {i : Fin m // i ∉ Set.range e}) : f j.val = ket j.val (x j.val) := by
      unfold f
      rw [Steane.replaceBits_outside _ _ _ _ j.property]
    let _ : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
    have hImage := (Equiv.ofInjective e e.injective).prod_comp (fun j => f j.val)
    change (∏ i : Fin n, f (e i)) = ∏ j : Set.range e, f j.val at hImage
    change (∏ j, f j) = untouched * ∏ i : Fin n, ket (e i) (y i)
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) f,← hImage]
    simp only [hOn,hOff,untouched,mul_comm]
  have hState : (fun y => untouched • wireProduct (ket ∘ e) y) = untouched • wireProduct (ket ∘ e) := rfl
  rw [Steane.runEmbedded_apply,funext hFiber,hState,Steane.runLayered_smul]
  exact mul_comm _ _

namespace PreparationTreeKind

theorem logicalInput_mem_resetWires (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    k.logicalInput v j ∈ k.resetWires v := by
  let i : Fin (2*7^v) := ⟨(Steane.encoderInput v).val,(Steane.encoderInput v).isLt.trans_le (by omega)⟩
  unfold resetWires
  refine List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨i,?_⟩⟩
  rfl

private theorem zeroWireProduct (n : ℕ) : wireProduct (fun _ : Fin n => (Pi.single false 1 : Bool → ℂ)) = zeroState n := by
  funext y
  by_cases h : y = (fun _ => false)
  · rw [h]
    simp [wireProduct,zeroState]
  · obtain ⟨i,hi⟩ : ∃ i, y i ≠ false := by simpa only [funext_iff,not_forall] using h
    rw [wireProduct,zeroState,if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hi])]

/-- After the actual reset and resource-creation gates, the original
logical input wires carry the full logical resource state. Every trap,
encoder workspace and spare control retains its prepared single-wire ket. -/
theorem run_logicalPreparation (k : PreparationTreeKind) (v : ℕ) (order : Bool) (x : Qubits (k.physicalWires v)) :
    let e := k.logicalInput v
    let ket (i : Fin (k.physicalWires v)) := if i ∈ k.resetWires v then Pi.single false 1 else equatorialState 0
    runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr e)) (MBQCRecordedCopy.plusRows (k.physicalWires v)) x =
      runLayer (k.logicalWord order) (zeroState k.logicalWires) (x ∘ e) *
        ∏ j : {i : Fin (k.physicalWires v) // i ∉ Set.range e}, ket j.val (x j.val) := by
  intro e ket
  rw [show runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr e)) (MBQCRecordedCopy.plusRows (k.physicalWires v)) =
    runLayer ((k.logicalWord order).map (Steane.embedInstr e))
      (runLayer (k.inputReset v) (MBQCRecordedCopy.plusRows (k.physicalWires v))) from List.foldl_append ..,k.run_inputReset]
  change runLayered (Steane.embedCircuit e [k.logicalWord order]) (wireProduct ket) x = _
  rw [runEmbedded_wireProduct]
  have hKet : ket ∘ e = fun _ => Pi.single false 1 := by
    funext i
    change (if e i ∈ k.resetWires v then _ else _) = _
    rw [if_pos (k.logicalInput_mem_resetWires v i)]
  rw [hKet,zeroWireProduct]
  rfl

end PreparationTreeKind

end

end QSampVerif
