import Theorems.Lem_QSampVerif_HNHonestSecondRound
import Theorems.Lem_QSampVerif_HNCompiledTrial
import Theorems.Lem_QSampVerif_NativeComplexConjugation
import Definitions.Def_QSampVerif_CorrectWithin

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open scoped Classical

noncomputable section

abbrev aliceWidth (capacity : ℕ) : ℕ := 11 + secondCoreWidth capacity

private abbrev aliceReferenceSlot (capacity : ℕ) (i : Fin (secondCoreWidth capacity)) : Prop :=
  questionWires capacity ≤ i.val ∧ i.val < questionWires capacity + 11

/-- Put the eleven auxiliary inputs at the start of Alice's evaluated
circuit, as required by the QFHE auxiliary-input interface. -/
def alicePlacement (capacity : ℕ) : Fin (secondCoreWidth capacity) ↪ Fin (aliceWidth capacity) where
  toFun i := if hi : aliceReferenceSlot capacity i then
    Fin.castLEEmb (Nat.le_add_right 11 _) ⟨i.val - questionWires capacity, by
      have h := hi.2
      omega⟩
    else Fin.natAdd 11 i
  inj' i j h := by
    dsimp only at h
    by_cases hi : aliceReferenceSlot capacity i <;> by_cases hj : aliceReferenceSlot capacity j
    · rw [dif_pos hi, dif_pos hj] at h
      have he := congrArg Fin.val h
      change i.val - questionWires capacity = j.val - questionWires capacity at he
      have hI := hi.1
      have hJ := hj.1
      exact Fin.ext (by omega)
    · rw [dif_pos hi, dif_neg hj] at h
      have he := congrArg Fin.val h
      change i.val - questionWires capacity = 11 + j.val at he
      have hI := hi.2
      omega
    · rw [dif_neg hi, dif_pos hj] at h
      have he := congrArg Fin.val h
      change 11 + i.val = j.val - questionWires capacity at he
      have hJ := hj.2
      omega
    · rw [dif_neg hi, dif_neg hj] at h
      exact (Fin.natAddEmb 11).injective h

def aliceInput (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    Fin frame ↪ Fin (aliceWidth capacity) :=
  (Fin.castLEEmb hFrame).trans ((NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)).trans
    (alicePlacement capacity))

def aliceReport (capacity : ℕ) : Fin 9 ↪ Fin (aliceWidth capacity) :=
  (secondReportWire capacity).trans (alicePlacement capacity)

/-- The same fixed classical-output circuit handles all first questions. Its
gates are the entrywise conjugates of Bob's native measurement programme. -/
def aliceCircuit (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) : COCircuit where
  N := aliceWidth capacity
  k := 11
  inW := List.ofFn (aliceInput capacity frame hFrame)
  circ := singletonLayers (Steane.embedCircuit (alicePlacement capacity)
    (conjugateNativeCircuit (honestSecondStep capacity).circ))
  outW := List.ofFn (aliceReport capacity)

theorem aliceCircuit_valid (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).Valid := by
  refine ⟨Nat.le_add_right _ _, List.nodup_ofFn_ofInjective (aliceInput capacity frame hFrame).injective,
    ?_, List.nodup_ofFn_ofInjective (aliceReport capacity).injective, singletonLayers_layerOk _⟩
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  let u := NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity) (Fin.castLEEmb hFrame i)
  have hh : ¬aliceReferenceSlot capacity u := fun h => (Nat.not_le_of_lt (i.isLt.trans_le hFrame)) h.1
  change 11 ≤ (alicePlacement capacity u).val
  rw [show alicePlacement capacity u = Fin.natAdd 11 u from dif_neg hh]
  change 11 ≤ 11 + u.val
  omega

@[simp] theorem aliceCircuit_input_length (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).inW.length = frame := List.length_ofFn

@[simp] theorem aliceCircuit_report_length (capacity frame : ℕ) (hFrame : frame ≤ questionWires capacity) :
    (aliceCircuit capacity frame hFrame).outW.length = 9 := List.length_ofFn

private theorem getD_replicate_false (n i : ℕ) : (List.replicate n false).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The self-delimited plaintext frame is already the native padded selector
word. Its delimiter and all further padding bits are zero. -/
theorem fixedCode_selector (capacity frame : ℕ) (q : Question 9) :
    (fun i : Fin (questionWires capacity) => (q.fixedCode frame).getD i.val false) =
      paddedBank capacity q.code := by
  funext i
  let bits := padEnc q.code
  have hCode : q.fixedCode frame =
      bits ++ List.replicate ((frame - (selfDelim q.code).length) + 1) false := by
    unfold Question.fixedCode
    change (bits ++ [false]) ++ List.replicate (frame - (selfDelim q.code).length) false = _
    rw [List.append_assoc, List.replicate_succ]
    rfl
  change (q.fixedCode frame).getD i.val false = bits.getD i.val false
  rw [hCode]
  by_cases h : i.val < bits.length
  · exact List.getD_append _ _ _ _ h
  · have hLe : bits.length ≤ i.val := by omega
    rw [List.getD_append_right _ _ _ _ hLe, getD_replicate_false, List.getD_eq_default _ _ hLe]

private theorem state_star {n : ℕ} (k : ℕ) (v : Qubits k → QState n) :
    (fun x => star (NativeFiniteChoice.state k v x)) =
      NativeFiniteChoice.state k (fun a y => star (v a y)) := by
  funext x
  rw [NativeFiniteChoice.state_apply, NativeFiniteChoice.state_apply]
  split <;> simp

/-- Alice's fixed dispatcher performs the complex conjugate of the selected
Bob operation. This is the correct transposed local instrument on EPR. -/
theorem aliceNative_run (capacity frame : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9)
    (hCode : q.code.length ≤ capacity) (ψ : QState secondBodyWidth) :
    runLayered (conjugateNativeCircuit (honestSecondStep capacity).circ)
        (loadX (honestSecondStep capacity).inW (q.fixedCode frame) (freshSecondState capacity ψ)) =
      NativeFiniteChoice.state (questionWires capacity) (fun a =>
        if a = paddedBank capacity q.code then
          fun y => star (runLayered (questionCircuit secondLayout q hAnswer) (fun z => star (ψ z)) y)
        else 0) := by
  let conjψ : QState secondBodyWidth := fun x => star (ψ x)
  have hReady : (fun x => star (freshSecondState capacity conjψ x)) = freshSecondState capacity ψ := by
    unfold freshSecondState
    rw [state_star]
    congr 1
    funext a y
    unfold NativeFiniteChoice.blankLabels
    split <;> simp [conjψ]
  have hLoad : (fun x => star (loadX (honestSecondStep capacity).inW (q.fixedCode frame)
      (freshSecondState capacity conjψ) x)) = loadX (honestSecondStep capacity).inW (q.fixedCode frame)
      (freshSecondState capacity ψ) := congrArg (loadX _ _) hReady
  rw [← hLoad, conjugateNativeCircuit_run]
  have hMask : xmask (honestSecondStep capacity).inW (q.fixedCode frame) =
      xmask (honestSecondStep capacity).inW (padEnc q.code) := by
    change xmask (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
        (q.fixedCode frame) = xmask (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
      (padEnc q.code)
    rw [Padded.xmask_ofFn, Padded.xmask_ofFn, fixedCode_selector]
    rfl
  have hMessage (φ : QState (secondCoreWidth capacity)) :
      loadX (honestSecondStep capacity).inW (q.fixedCode frame) φ =
        loadX (honestSecondStep capacity).inW (padEnc q.code) φ := by
    unfold loadX
    rw [hMask]
  rw [hMessage, honestSecondStep_run capacity q hAnswer hCode conjψ, state_star]
  congr 1
  funext a y
  simp only [ite_apply]
  split <;> simp [conjψ]

end

end QSampVerif.HNTest.NativeMeasurement
