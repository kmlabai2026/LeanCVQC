import Theorems.Lem_QSampVerif_HNSourceSecondAmplitude
import Theorems.Lem_QSampVerif_HNIdealSourceTest

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

abbrev secondBodyBasis (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) : Qubits secondBodyWidth :=
  (x ∘ secondBank A d capacity hK.ge) ∘ bodyWire secondBodyWidth (questionWires capacity)

/-- The classical coordinates fixed by the two literal input messages and
the recorded first report. Only the Eval and Bob body coordinates vary. -/
structure SecondOutputReady (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x : Qubits (scheduleWidth A d capacity)) : Prop where
  unused : secondUnusedSuffix A d capacity x
  spectators : d.sameSpectators A E hFit base (x ∘ firstBank A d capacity)
  report : (x ∘ firstBank A d capacity) ∘ d.reportWires A = a
  selector : (x ∘ secondBank A d capacity hK.ge) ∘ selectorWire secondBodyWidth (questionWires capacity) =
    paddedBank capacity q.code
  clean : ∀ i, (x ∘ secondBank A d capacity hK.ge) (cleanWire secondBodyWidth (questionWires capacity) i) = false

private def configureCore (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) : Qubits (secondCoreWidth capacity) :=
  Steane.replaceBits (bodyWire secondBodyWidth (questionWires capacity))
    (Steane.replaceBits (selectorWire secondBodyWidth (questionWires capacity)) (fun _ => false) label) b

private theorem configureCore_body (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) :
    configureCore capacity label b ∘ bodyWire secondBodyWidth (questionWires capacity) = b := by
  funext j
  exact Steane.replaceBits_inside (bodyWire secondBodyWidth (questionWires capacity)) _ b j

private theorem configureCore_selector (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) :
    configureCore capacity label b ∘ selectorWire secondBodyWidth (questionWires capacity) = label := by
  funext j
  have h : ¬∃ i, bodyWire secondBodyWidth (questionWires capacity) i =
      selectorWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change questionWires capacity + i.val = j.val at hv
    have hj := j.isLt
    omega
  change configureCore capacity label b (selectorWire secondBodyWidth (questionWires capacity) j) = label j
  rw [configureCore, Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_inside]

private theorem configureCore_clean (capacity : ℕ) (label : Qubits (questionWires capacity))
    (b : Qubits secondBodyWidth) (j : Fin (questionWires capacity)) :
    configureCore capacity label b (cleanWire secondBodyWidth (questionWires capacity) j) = false := by
  have hB : ¬∃ i, bodyWire secondBodyWidth (questionWires capacity) i =
      cleanWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change questionWires capacity + i.val = questionWires capacity + secondBodyWidth + j.val at hv
    have hi := i.isLt
    omega
  have hC : ¬∃ i, selectorWire secondBodyWidth (questionWires capacity) i =
      cleanWire secondBodyWidth (questionWires capacity) j := by
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val = questionWires capacity + secondBodyWidth + j.val at hv
    have hi := i.isLt
    omega
  rw [configureCore, Steane.replaceBits_outside _ _ _ _ hB, Steane.replaceBits_outside _ _ _ _ hC]

private def packOutput (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    Qubits (scheduleWidth A d capacity) :=
  let b := Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) p.1
  let x := Steane.replaceBits (firstBank A d capacity) (fun _ => false) b
  Steane.replaceBits (secondBank A d capacity hK.ge) x (configureCore capacity (paddedBank capacity q.code) p.2)

private theorem packOutput_core (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    packOutput A d capacity hK E hFit base a q p ∘ secondBank A d capacity hK.ge =
      configureCore capacity (paddedBank capacity q.code) p.2 := by
  funext j
  exact Steane.replaceBits_inside (secondBank A d capacity hK.ge) _ _ j

private theorem packOutput_first (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    packOutput A d capacity hK E hFit base a q p ∘ firstBank A d capacity =
      Steane.replaceBits (d.reference A)
        (Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) p.1)
        (configureCore capacity (paddedBank capacity q.code) p.2 ∘ secondReferenceWire d capacity hK) := by
  unfold packOutput
  rw [secondBank_firstFiber A d capacity hK]
  congr 1
  funext i
  exact Steane.replaceBits_inside (firstBank A d capacity) _ _ i

@[simp] private theorem packOutput_eval (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    (packOutput A d capacity hK E hFit base a q p ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = p.1 := by
  rw [packOutput_first]
  funext i
  change Steane.replaceBits (d.reference A) _ _ (d.evalInput A E hFit i) = _
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_reference A E hFit i j hj.symm),
    Steane.replaceBits_inside]

@[simp] private theorem packOutput_body (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    secondBodyBasis A d capacity hK (packOutput A d capacity hK E hFit base a q p) = p.2 := by
  unfold secondBodyBasis
  rw [packOutput_core, configureCore_body]

private theorem packOutput_ready (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    SecondOutputReady A d capacity hK E hFit base a q (packOutput A d capacity hK E hFit base a q p) := by
  constructor
  · intro i hi
    rw [packOutput, Steane.replaceBits_outside _ _ _ _ (secondBank_off_unusedSuffix A d capacity hK i hi)]
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change j.val = d.width A + i.val at hv
    have h := j.isLt
    omega
  · intro i he hr ha
    rw [packOutput_first, Steane.replaceBits_outside _ _ _ _ hr, Steane.replaceBits_outside _ _ _ _ he,
      Steane.replaceBits_outside _ _ _ _ ha]
  · rw [packOutput_first]
    funext i
    change Steane.replaceBits (d.reference A) _ _ (d.reportWires A i) = _
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.report_off_reference A i j hj.symm),
      Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_report A E hFit j i hj),
      Steane.replaceBits_inside]
  · rw [packOutput_core, configureCore_selector]
  · rw [packOutput_core]
    exact configureCore_clean capacity _ _

/-- The two live coordinates determine a unique physical basis vector within
the ready sector. -/
theorem secondOutputReady_ext (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x y : Qubits (scheduleWidth A d capacity))
    (hx : SecondOutputReady A d capacity hK E hFit base a q x)
    (hy : SecondOutputReady A d capacity hK E hFit base a q y)
    (hEval : (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit =
      (y ∘ firstBank A d capacity) ∘ d.evalInput A E hFit)
    (hBody : secondBodyBasis A d capacity hK x = secondBodyBasis A d capacity hK y) : x = y := by
  let l := firstBank A d capacity
  let s := secondBank A d capacity hK.ge
  have hSecond : x ∘ s = y ∘ s := by
    funext i
    rcases selector_body_clean_cover secondBodyWidth (questionWires capacity) i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun (hx.selector.trans hy.selector.symm) j
    · exact congrFun hBody j
    · exact (hx.clean j).trans (hy.clean j).symm
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change x (l j) = y (l j)
    by_cases he : ∃ i, d.evalInput A E hFit i = j
    · obtain ⟨i, rfl⟩ := he
      exact congrFun hEval i
    by_cases hr : ∃ i, d.reference A i = j
    · obtain ⟨i, rfl⟩ := hr
      rw [← secondBank_full_reference A d capacity hK i]
      exact congrFun hSecond (secondReferenceWire d capacity hK i)
    by_cases ha : ∃ i, d.reportWires A i = j
    · obtain ⟨i, rfl⟩ := ha
      exact congrFun (hx.report.trans hy.report.symm) i
    exact (hx.spectators j he hr ha).symm.trans (hy.spectators j he hr ha)
  · by_cases hj : sourceReferenceSlot capacity j
    · exact (hx.unused j hj).trans (hy.unused j hj).symm
    ·
      rw [← secondBank_external A d capacity hK.ge j hj]
      exact congrFun hSecond j

def sourceTestOutputBasis (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) :
    Qubits E.N × Qubits secondBodyWidth ↪ Qubits (scheduleWidth A d capacity) where
  toFun := packOutput A d capacity hK E hFit base a q
  inj' p z h := Prod.ext
    (by simpa only [packOutput_eval] using congrArg (fun x => (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) h)
    (by simpa only [packOutput_body] using congrArg (secondBodyBasis A d capacity hK) h)

@[simp] theorem sourceTestOutputBasis_eval (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    (sourceTestOutputBasis A d capacity hK E hFit base a q p ∘ firstBank A d capacity) ∘
      d.evalInput A E hFit = p.1 := packOutput_eval A d capacity hK E hFit base a q p

@[simp] theorem sourceTestOutputBasis_body (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (p : Qubits E.N × Qubits secondBodyWidth) :
    secondBodyBasis A d capacity hK (sourceTestOutputBasis A d capacity hK E hFit base a q p) = p.2 :=
  packOutput_body A d capacity hK E hFit base a q p

theorem sourceTestOutputBasis_range (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (q : Question 9) (x : Qubits (scheduleWidth A d capacity)) :
    x ∈ Set.range (sourceTestOutputBasis A d capacity hK E hFit base a q) ↔
      SecondOutputReady A d capacity hK E hFit base a q x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact packOutput_ready A d capacity hK E hFit base a q p
  · intro hx
    let p := ((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit, secondBodyBasis A d capacity hK x)
    refine ⟨p, secondOutputReady_ext A d capacity hK E hFit base a q _ _ (packOutput_ready A d capacity hK E hFit base a q p)
      hx (packOutput_eval A d capacity hK E hFit base a q p) (packOutput_body A d capacity hK E hFit base a q p)⟩

end

end QSampVerif.HNTest.NativeMeasurement
