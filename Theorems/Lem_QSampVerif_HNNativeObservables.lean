import Theorems.Lem_QSampVerif_HNNativeBellMeasurement
import Theorems.Lem_QSampVerif_HNNativeWordMeasurement
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

abbrev observableWidth : ℕ := 12

def sourceData : Fin 9 ↪ Fin observableWidth := Fin.castLEEmb (by decide)

def conjugationWire : Fin observableWidth := 9

def squareWire : Fin observableWidth := 10

def conjugationScratch : Fin observableWidth := 11

private def zWord {n : ℕ} (i : Fin n) : List (Instr n) := [.s i, .s i]

/-- Rotate into the appropriate basis, apply the sign of its outcome, and
undo the rotation. -/
def axisReflection {n : ℕ} (i : Fin n) (w : Axis) : List (Instr n) :=
  bobAxisWord i w ++ zWord i ++ (bobAxisWord i w).reverse.flatMap inverseInstruction

private theorem zWord_run {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer (zWord i) ψ x = answerSign (x i) * ψ x := by
  have hUpdate := Function.update_eq_self i x
  cases hi : x i <;> simp only [hi] at hUpdate
  all_goals simp [zWord, runLayer, Instr.apply, apply1, sMat, hi, answerSign, hUpdate, ← mul_assoc, Complex.I_sq]

theorem axisReflection_run {n : ℕ} (i : Fin n) (w : Axis) (ψ : QState n) :
    runLayer (axisReflection i w) ψ = runLayered (inverseNativeCircuit [bobAxisWord i w])
      (fun x => answerSign (x i) * apply1 (bobLocalMeasurement w) i ψ x) := by
  have hApp (a b : List (Instr n)) (φ : QState n) : runLayer (a ++ b) φ = runLayer b (runLayer a φ) :=
    List.foldl_append ..
  rw [axisReflection, hApp, hApp, bobAxisWord_run, inverseNativeCircuit, singletonLayers_run]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  change runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)
      (runLayer (zWord i) (apply1 (bobLocalMeasurement w) i ψ)) =
    runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)
      (fun x => answerSign (x i) * apply1 (bobLocalMeasurement w) i ψ x)
  exact congrArg (runLayer ((bobAxisWord i w).reverse.flatMap inverseInstruction)) (funext (zWord_run _ _))

/-- Parities act on the nine source data positions alone. -/
def parityWord (label : ParityLabel 9) : List (Instr 9) :=
  ((List.finRange 9).filter label.2).flatMap (fun i => axisReflection i (axes label.1 i))

def conjugationControl : ControlledWordLayout 9 observableWidth where
  data := sourceData
  control := conjugationWire
  scratch := conjugationScratch
  controlOffData i := by
    intro h
    have he := congrArg Fin.val h
    change 9 = i.val at he
    have hi := i.isLt
    omega
  scratchOffData i := by
    intro h
    have he := congrArg Fin.val h
    change 11 = i.val at he
    have hi := i.isLt
    omega
  distinct := by decide

/-- Native realization of the five classes of small HN observable labels.
The conjugation flag controls the choice between its two parity words. -/
def smallWord : Small 9 → List (Instr observableWidth)
  | .parity p => (parityWord p).map (Steane.embedInstr sourceData)
  | .productX p => (parityWord p).map (Steane.embedInstr sourceData) ++ [.x conjugationWire]
  | .conjugate a b =>
    [.x conjugationWire] ++ (conjugationControl.circuit (parityWord a)).flatten ++
      [.x conjugationWire] ++ (conjugationControl.circuit (parityWord b)).flatten
  | .auxiliaryX => [.x conjugationWire]
  | .auxiliaryZ => zWord conjugationWire

/-- The completion of a Magic Square uses an independent qubit for its
second anticommuting pair. Rows and columns use the paper's cell indexing. -/
def squareWord (a b : Small 9) (row col : Fin 3) : List (Instr observableWidth) :=
  let A := smallWord a
  let B := smallWord b
  let X := [Instr.x squareWire]
  let Z := zWord squareWire
  (![![X, A, X ++ A],
      ![B, Z, B ++ Z],
      ![X ++ B, A ++ Z, (X ++ B) ++ (A ++ Z)]] : Fin 3 → Fin 3 → List (Instr observableWidth)) row col

@[simp] theorem squareWord_A (a b : Small 9) : squareWord a b 0 1 = smallWord a := rfl
@[simp] theorem squareWord_B (a b : Small 9) : squareWord a b 1 0 = smallWord b := rfl

def observableWord : Observable 9 → List (Instr observableWidth)
  | .small q => smallWord q
  | .magic a b row col => squareWord a b row col

/-- Placement of all nine output slots, the two auxiliary Bell halves,
and the two scratch wires of the fixed second response. -/
structure ObservableLayout (m : ℕ) where
  data : Fin observableWidth ↪ Fin m
  report : Fin 9 ↪ Fin m
  scratch : Fin m
  reportOffData : ∀ i j, report i ≠ data j
  scratchOffData : ∀ i, scratch ≠ data i
  scratchOffReport : ∀ i, scratch ≠ report i

def ObservableLayout.basisLayout {m : ℕ} (L : ObservableLayout m) : BasisLayout m where
  data := sourceData.trans L.data
  report := L.report
  disjoint := fun i j h => L.reportOffData j (sourceData i) h.symm

def ObservableLayout.slot {m : ℕ} (L : ObservableLayout m) (i : Fin 9) : ControlledWordLayout observableWidth m where
  data := L.data
  control := L.report i
  scratch := L.scratch
  controlOffData := L.reportOffData i
  scratchOffData := L.scratchOffData
  distinct := (L.scratchOffReport i).symm

/-- Deposit an ordered list of observable outcomes in the initial report
slots. Each slot receives its own coherent Hadamard probe. -/
def jointCircuit {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9)) (h : qs.length ≤ 9) : Layered m :=
  (List.finRange qs.length).flatMap fun i => wordMeasurement (L.slot (Fin.castLEEmb h i))
    (observableWord (qs.get i))

theorem jointCircuit_valid {m : ℕ} (L : ObservableLayout m) (qs : List (Observable 9))
    (h : qs.length ≤ 9) : ∀ l ∈ jointCircuit L qs h, LayerOk l := by
  intro l hl
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
  exact wordMeasurement_valid _ _ _ hi

def questionCircuit {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) : Layered m :=
  match q with
  | .basis b => basisCircuit L.basisLayout b
  | .bell shifted => bellCircuit L.basisLayout shifted
  | .small q => jointCircuit L [q] (by simp)
  | .joint qs => jointCircuit L qs h

theorem questionCircuit_valid {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    ∀ l ∈ questionCircuit L q h, LayerOk l := by
  cases q
  · exact basisCircuit_valid _ _
  · exact jointCircuit_valid _ _ _
  · exact jointCircuit_valid _ _ _
  · exact bellCircuit_valid _ _

/-- An instantiated second question always reports on the same nine wires. -/
def fixedSecondStep {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) : RoundStep m where
  inW := []
  circ := questionCircuit L q h
  outW := List.ofFn L.report

theorem fixedSecondStep_valid {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    (fixedSecondStep L q h).inW.Nodup ∧ (fixedSecondStep L q h).outW.Nodup ∧
      ∀ l ∈ (fixedSecondStep L q h).circ, LayerOk l :=
  ⟨List.nodup_nil, List.nodup_ofFn_ofInjective L.report.injective, questionCircuit_valid _ _ _⟩

@[simp] theorem fixedSecondStep_width {m : ℕ} (L : ObservableLayout m) (q : Question 9) (h : q.answerBits ≤ 9) :
    (fixedSecondStep L q h).outW.length = 9 :=
  List.length_ofFn

end QSampVerif.HNTest.NativeMeasurement
