import Theorems.Lem_QSampVerif_HNSourceSecondFiber

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem sourceRefFits (d : RoundBounds) (hK : d.source.k = 11) : d.source.k ≤ secondBodyWidth := by
  change d.source.k ≤ 22
  omega

private theorem freshSecondState_injective (capacity : ℕ) : Function.Injective (freshSecondState capacity) := by
  intro ψ φ he
  funext z
  let n := secondBodyWidth
  let k := questionWires capacity
  let e := bodyWire n k
  let u : Qubits (secondCoreWidth capacity) := Steane.replaceBits e (fun _ => false) z
  have hBody : u ∘ e = z := funext fun i => Steane.replaceBits_inside e (fun _ => false) z i
  have hSel : u ∘ selectorWire n k = fun _ => false := by
    funext i
    change u (selectorWire n k i) = false
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = i.val at hv
    have h := i.isLt
    omega
  have hClean (i : Fin k) : u (cleanWire n k i) = false := by
    apply Steane.replaceBits_outside
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = k + n + i.val at hv
    have h := j.isLt
    omega
  have hFresh (v : QState secondBodyWidth) : freshSecondState capacity v u = v z := by
    unfold freshSecondState
    rw [state_apply, if_pos hClean, blankLabels, if_pos hSel, hBody]
  exact (hFresh ψ).symm.trans ((congrFun he u).trans (hFresh φ))

/-- Expected input to Bob's body in a fixed sector of the full two-round
schedule, after the first output has been projected. -/
def projectedSecondBody (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k) (a : Qubits d.pipeline.reports)
    (x : Qubits (scheduleWidth A d capacity)) : QState secondBodyWidth :=
  let z := x ∘ firstBank A d capacity
  if secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = a then
    auxiliarySeed (sourceRefFits d hK) (fun y => paddedProject E hReports a φ (z ∘ d.evalInput A E hFit, y))
  else 0

/-- The honest second circuit acts on exactly the retained reference component,
with its zeroed non-reference wires freshly initialized. -/
theorem afterFirstReport_secondFiber (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity)) :
    (fun y => afterFirstReport A d capacity packet a (Steane.replaceBits (secondBank A d capacity hK.ge) x y)) =
    freshSecondState capacity (projectedSecondBody A d capacity hK E hFit hReports base φ
      (firstReportEquiv A d capacity a) x) := by
  let l := firstBank A d capacity
  let e := secondBank A d capacity hK.ge
  let r := secondReferenceWire d capacity hK
  let α := firstReportEquiv A d capacity a
  let z := x ∘ l
  funext y
  let u := Steane.replaceBits e x y
  let w := u ∘ l
  have hReplace : w = Steane.replaceBits (d.reference A) z (y ∘ r) := secondBank_firstFiber A d capacity hK x y
  have hData : w ∘ d.evalInput A E hFit = z ∘ d.evalInput A E hFit := by
    rw [hReplace]
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_reference A E hFit i j hj.symm)
  have hReport : w ∘ d.reportWires A = z ∘ d.reportWires A := by
    rw [hReplace]
    funext i
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.report_off_reference A i j hj.symm)
  have hRef : w ∘ d.reference A = y ∘ r := by
    rw [hReplace]
    exact funext fun j => Steane.replaceBits_inside _ z (y ∘ r) j
  have hSpec : d.sameSpectators A E hFit base w ↔ d.sameSpectators A E hFit base z := by
    have hw (j : Fin (d.width A)) (hr : ¬ ∃ i, d.reference A i = j) : w j = z j := by
      rw [hReplace]
      exact Steane.replaceBits_outside _ _ _ _ hr
    exact ⟨fun h j h₁ h₂ h₃ => (h j h₁ h₂ h₃).trans (hw j h₂),
      fun h j h₁ h₂ h₃ => (h j h₁ h₂ h₃).trans (hw j h₂).symm⟩
  let selector := y ∘ selectorWire secondBodyWidth (questionWires capacity)
  let body := y ∘ bodyWire secondBodyWidth (questionWires capacity)
  let clean := ∀ i, y (cleanWire secondBodyWidth (questionWires capacity) i) = false
  let tail := ∀ i : Fin secondBodyWidth, d.source.k ≤ i.val → body i = false
  let sector := secondUnusedSuffix A d capacity x
  let spect := d.sameSpectators A E hFit base z
  let raw := z ∘ d.reportWires A
  let observed := paddedOutcome hReports (fun i => (z ∘ d.evalInput A E hFit) (E.outW.get i))
  have hTail : (∀ i : Fin secondBodyWidth, 11 ≤ i.val → body i = false) ↔ tail := by
    dsimp only [tail]
    rw [hK]
  have hFresh : freshSuffix A d capacity u ↔ sector ∧ (selector = (fun _ => false) ∧ clean ∧ tail) := by
    change freshSuffix A d capacity (Steane.replaceBits (secondBank A d capacity hK.ge) x y) ↔ _
    rw [secondBank_suffixFiber A d capacity hK, secondCore_zero_off_reference capacity]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hTail))
  have hRead : evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) = observed :=
    evalReport_eq E _ hReports _
  change afterFirstReport A d capacity packet a u =
    freshSecondState capacity (projectedSecondBody A d capacity hK E hFit hReports base φ α x) y
  rw [afterFirstReport_amplitude]
  change (if freshSuffix A d capacity u ∧ w ∘ d.reportWires A = α then _ else _) = _
  rw [hFirst w, hFresh, hData, hReport, hRef, hSpec, hRead]
  unfold freshSecondState
  rw [state_apply, blankLabels]
  unfold projectedSecondBody
  by_cases hc : clean
  · by_cases hs : selector = (fun _ => false)
    · by_cases hu : sector <;> by_cases hp : spect <;> by_cases hr : raw = α <;>
        simp only [clean, selector, sector, spect, raw, z, l] at hc hs hu hp hr <;>
        simp only [clean, selector, sector, z, l, hc, hs, hu, hp, hr, true_and, false_and,
          and_true, and_false, if_true, if_false, ite_self, Pi.zero_apply]
      have hAllTrue : ∀ _i : Fin (questionWires capacity), True := fun _ => trivial
      have hTailOnly : ((∀ _i : Fin (questionWires capacity), True) ∧ tail) ↔ tail :=
        ⟨And.right, fun h => ⟨hAllTrue, h⟩⟩
      rw [if_congr hTailOnly rfl rfl, if_pos hAllTrue]
      by_cases he : α = observed
      · rw [if_pos he]
        by_cases ht : tail
        · rw [if_pos ht, auxiliarySeed, if_pos (show ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
          unfold paddedProject
          rw [if_pos (show paddedOutcome hReports (fun i =>
            (((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) (E.outW.get i))) = α from he.symm)]
          rfl
        · rw [if_neg ht, auxiliarySeed, if_neg (show ¬ ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
      · rw [if_neg he]
        by_cases ht : tail
        · rw [if_pos ht, auxiliarySeed, if_pos (show ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
          unfold paddedProject
          rw [if_neg (show paddedOutcome hReports (fun i =>
            (((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit) (E.outW.get i))) ≠ α from Ne.symm he)]
        · rw [if_neg ht, auxiliarySeed, if_neg (show ¬ ∀ i : Fin secondBodyWidth,
              d.source.k ≤ i.val → (y ∘ bodyWire secondBodyWidth (questionWires capacity)) i = false from ht)]
    · simp only [clean, selector] at hc hs
      simp [clean, selector, hc, hs]
  · simp only [clean] at hc
    simp only [clean, hc, false_and, and_false, if_false]

/-- Exact amplitude of the attached second response on the same reference
vector as the padded Eval correctness experiment. -/
theorem attachedSecond_projected_run (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (hAnswer : q.answerBits ≤ 9) (hCode : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    let S := attachedSecond A d capacity hK.ge
    let e := secondBank A d capacity hK.ge
    runLayered S.circ (loadX S.inW (padEnc q.code) (afterFirstReport A d capacity packet a)) x =
      NativeFiniteChoice.state (questionWires capacity) (fun label =>
        if label = paddedBank capacity q.code then
          runLayered (questionCircuit secondLayout q hAnswer)
            (projectedSecondBody A d capacity hK E hFit hReports base φ (firstReportEquiv A d capacity a) x)
        else 0) (x ∘ e) := by
  obtain ⟨body, hBody, hRun⟩ := attachedSecond_run A d capacity hK.ge packet a q hAnswer hCode x
  have hFiber := afterFirstReport_secondFiber A d capacity hK packet E hFit hReports base φ hFirst a x
  have hEq := freshSecondState_injective capacity (hBody.symm.trans hFiber)
  rw [hEq] at hRun
  exact hRun

end

end QSampVerif.HNTest.NativeMeasurement
