import Theorems.Lem_QSampVerif_HNNativeJointMeasurement
import Theorems.Lem_QSampVerif_HNQuestionDecoding
import Theorems.Lem_QSampVerif_HNTestSampler
import Theorems.Lem_QSampVerif_NativeFiniteInput

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeRoundSerializer
open scoped Classical

abbrev secondBodyWidth : ℕ := 22
def questionCap : ℕ := Question.frameWidth 9
abbrev questionWires (capacity : ℕ) : ℕ := 2 * capacity
abbrev secondCoreWidth (capacity : ℕ) : ℕ := NativeFiniteChoice.width secondBodyWidth (questionWires capacity)

/-- The first eleven body coordinates are the original source references.
The remaining coordinates provide the two native work bits and nine reports. -/
def secondLayout : ObservableLayout secondBodyWidth where
  data := Fin.castLEEmb (by decide)
  report := wireOffset 12 (by decide)
  scratch := 21
  reportOffData i j h := by
    have hv := congrArg Fin.val h
    change 12 + i.val = j.val at hv
    have hj := j.isLt
    change j.val < 12 at hj
    omega
  scratchOffData i h := by
    have hv := congrArg Fin.val h
    change 21 = i.val at hv
    have hi := i.isLt
    change i.val < 12 at hi
    omega
  scratchOffReport i h := by
    have hv := congrArg Fin.val h
    change 21 = 12 + i.val at hv
    have hi := i.isLt
    omega

/-- Each padded literal question selects a fixed native measurement programme.
An unrecognized message leaves the core alone. -/
noncomputable def questionBranch (capacity : ℕ) (a : Qubits (questionWires capacity)) : Layered secondBodyWidth :=
  if h : ∃ q : Question 9, q.answerBits ≤ 9 ∧ q.code.length ≤ capacity ∧ paddedBank capacity q.code = a then
    questionCircuit secondLayout (Classical.choose h) (Classical.choose_spec h).1
  else []

private theorem questionCircuit_congr {m : ℕ} (L : ObservableLayout m) {u v : Question 9} (h : u = v)
    (hu : u.answerBits ≤ 9) (hv : v.answerBits ≤ 9) :
    questionCircuit L u hu = questionCircuit L v hv := by
  subst v
  rfl

theorem questionBranch_lit (capacity : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity) :
    questionBranch capacity (paddedBank capacity q.code) = questionCircuit secondLayout q hAnswer := by
  let a := paddedBank capacity q.code
  have h : ∃ u : Question 9, u.answerBits ≤ 9 ∧ u.code.length ≤ capacity ∧ paddedBank capacity u.code = a :=
    ⟨q, hAnswer, hCode, rfl⟩
  change questionBranch capacity a = _
  rw [questionBranch, dif_pos h]
  have he : Classical.choose h = q :=
    Question.loadedCode_eq (Classical.choose_spec h).2.1 hCode (Classical.choose_spec h).2.2
  exact questionCircuit_congr _ he _ _

def secondReportWire (capacity : ℕ) : Fin 9 ↪ Fin (secondCoreWidth capacity) :=
  secondLayout.report.trans (NativeFiniteChoice.bodyWire secondBodyWidth (questionWires capacity))

/-- One fixed second-response circuit receives the literal cleartext question
on its selector wires and measures only the nine designated report wires. -/
noncomputable def honestSecondStep (capacity : ℕ) : RoundStep (secondCoreWidth capacity) where
  inW := List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity))
  circ := singletonLayers (NativeFiniteChoice.circuit (questionWires capacity) (questionBranch capacity))
  outW := List.ofFn (secondReportWire capacity)

theorem honestSecondStep_valid (capacity : ℕ) :
    (honestSecondStep capacity).inW.Nodup ∧ (honestSecondStep capacity).outW.Nodup ∧
      ∀ l ∈ (honestSecondStep capacity).circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective (NativeFiniteChoice.selectorWire _ _).injective,
    List.nodup_ofFn_ofInjective (secondReportWire capacity).injective, singletonLayers_layerOk _⟩

@[simp] theorem honestSecondStep_report_width (capacity : ℕ) : (honestSecondStep capacity).outW.length = 9 :=
  List.length_ofFn

noncomputable def freshSecondState (capacity : ℕ) (ψ : QState secondBodyWidth) : QState (secondCoreWidth capacity) :=
  NativeFiniteChoice.state (questionWires capacity) (NativeFiniteChoice.blankLabels (questionWires capacity) ψ)

/-- The second-response schedule implements the exact chosen question branch
on an arbitrary core state and freshly initialized message/scratch wires. -/
theorem honestSecondStep_run (capacity : ℕ) (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (ψ : QState secondBodyWidth) :
    runLayered (honestSecondStep capacity).circ
      (loadX (honestSecondStep capacity).inW (padEnc q.code) (freshSecondState capacity ψ)) =
      NativeFiniteChoice.state (questionWires capacity) (fun a => if a = paddedBank capacity q.code then
        runLayered (questionCircuit secondLayout q hAnswer) ψ else 0) := by
  rw [honestSecondStep, singletonLayers_run]
  change runLayered (NativeFiniteChoice.circuit (questionWires capacity) (questionBranch capacity))
    (loadX (List.ofFn (NativeFiniteChoice.selectorWire secondBodyWidth (questionWires capacity)))
      (padEnc q.code) (freshSecondState capacity ψ)) = _
  unfold freshSecondState
  rw [NativeFiniteChoice.circuit_load_run]
  change NativeFiniteChoice.state (questionWires capacity) (fun a => if a = paddedBank capacity q.code then
    runLayered (questionBranch capacity (paddedBank capacity q.code)) ψ else 0) = _
  rw [questionBranch_lit capacity q hAnswer hCode]

theorem secondQuestion_fits (q : Question 9) (h : q.jointSize ≤ 3) :
    q.answerBits ≤ 9 ∧ q.code.length ≤ questionCap := by
  constructor
  · cases q
    · exact le_rfl
    · simp [Question.answerBits]
    · exact h.trans (by decide)
    · rename_i shifted
      cases shifted <;> decide
  · have hFit := q.code_fits (fun qs he => by rwa [he] at h)
    change q.code.length ≤ Question.frameWidth 9
    omega

theorem sourceSecondQuestion_fits (c : SourceTestCoins) :
    (sourceTrial c).second.answerBits ≤ 9 ∧ (sourceTrial c).second.code.length ≤ questionCap :=
  secondQuestion_fits _ (cliffordTrial_withinFrame c).2

end QSampVerif.HNTest.NativeMeasurement
