import Theorems.Lem_QSampVerif_HNSourceSecondOutput

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval NativeFiniteChoice
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem readout_weight {n : ℕ} (w : List (Fin n)) (ψ : QState n)
    (accept : Qubits w.length → Bool) :
    (∑ b : Qubits w.length, if accept b then bornWeight (project w b ψ) else 0) =
      ∑ x : Qubits n, if accept (fun i => x (w.get i)) then ‖ψ x‖ ^ 2 else 0 := by
  have hTerm (b : Qubits w.length) :
      (if accept b then bornWeight (project w b ψ) else 0) =
        ∑ x : Qubits n, if accept b ∧ (fun i => x (w.get i)) = b then ‖ψ x‖ ^ 2 else 0 := by
    by_cases ha : accept b = true
    · simp only [ha, if_true, true_and, bornWeight, project]
      apply Finset.sum_congr rfl
      intro x _
      by_cases he : (fun i => x (w.get i)) = b
      · rw [if_pos he, if_pos (fun i => congrFun he i)]
      · rw [if_neg he, if_neg (fun h => he (funext h))]
        simp
    · simp [ha]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits w.length := fun i => x (w.get i)
  rw [Finset.sum_eq_single a]
  · simp [a]
  · intro b _ hb
    have h : (fun i => x (w.get i)) ≠ b := fun eq => hb eq.symm
    exact if_neg (fun he => h he.2)
  · simp

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem attachedSecond_reportLength (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11) :
    (attachedSecond A d capacity hK.ge).outW.length = 9 := by
  simp [attachedSecond]

theorem attachedSecond_report (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (x : Qubits (scheduleWidth A d capacity)) :
    List.ofFn (fun i => x ((attachedSecond A d capacity hK.ge).outW.get i)) =
      bodyReport (secondBodyBasis A d capacity hK x) := by
  apply List.ext_getElem
  · simp [bodyReport, attachedSecond_reportLength A d capacity hK]
  · intro i hi hj
    have ht : i < 9 := by simpa [bodyReport] using hj
    have hL : i < ((List.ofFn (secondReportWire capacity)).map (secondBank A d capacity hK.ge)).length := by
      simpa using ht
    have hR : i < (List.ofFn (secondBodyBasis A d capacity hK x ∘ secondLayout.report)).length := by
      simpa using ht
    rw [List.getElem_ofFn]
    change x (((List.ofFn (secondReportWire capacity)).map (secondBank A d capacity hK.ge))[i]'hL) =
      (List.ofFn (secondBodyBasis A d capacity hK x ∘ secondLayout.report))[i]'hR
    rw [List.getElem_map, List.getElem_ofFn, List.getElem_ofFn]
    rfl

def secondResponseState (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (a : Qubits (attachedFirst A d capacity).outW.length) (q : Question 9) :
    QState (scheduleWidth A d capacity) :=
  let P := attachedSecond A d capacity hK.ge
  runLayered P.circ (loadX P.inW (padEnc q.code) (afterFirstReport A d capacity packet a))

theorem secondResponseState_apply (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ capacity)
    (x : Qubits (scheduleWidth A d capacity)) :
    secondResponseState A d capacity hK packet a q x =
      if SecondOutputReady A d capacity hK E hFit base (firstReportEquiv A d capacity a) q x then
        runLayered (questionCircuit secondLayout q ha) (auxiliarySeed (sourceRefFits d hK)
          (fun y => paddedProject E hReports (firstReportEquiv A d capacity a) φ
            ((x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit, y))) (secondBodyBasis A d capacity hK x)
      else 0 := by
  let α := firstReportEquiv A d capacity a
  let e := secondBank A d capacity hK.ge
  let z := x ∘ firstBank A d capacity
  let M := questionCircuit secondLayout q ha
  have hRun := attachedSecond_projected_run A d capacity hK packet E hFit hReports base φ hFirst a q ha hc x
  change secondResponseState A d capacity hK packet a q x =
    NativeFiniteChoice.state (questionWires capacity)
      (fun b => if b = paddedBank capacity q.code then
        runLayered M (projectedSecondBody A d capacity hK E hFit hReports base φ α x) else 0) (x ∘ e) at hRun
  rw [hRun, state_apply]
  by_cases hClean : ∀ i, (x ∘ e) (cleanWire secondBodyWidth (questionWires capacity) i) = false
  · rw [if_pos hClean]
    by_cases hLabel : (x ∘ e) ∘ selectorWire secondBodyWidth (questionWires capacity) = paddedBank capacity q.code
    · rw [if_pos hLabel]
      unfold projectedSecondBody
      change runLayered M
          (if secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = α then
            auxiliarySeed (sourceRefFits d hK) (fun y =>
              paddedProject E hReports α φ (z ∘ d.evalInput A E hFit, y))
          else 0) _ = _
      by_cases hSpec : secondUnusedSuffix A d capacity x ∧ d.sameSpectators A E hFit base z ∧ z ∘ d.reportWires A = α
      · have hReady : SecondOutputReady A d capacity hK E hFit base α q x :=
          ⟨hSpec.1, hSpec.2.1, hSpec.2.2, hLabel, hClean⟩
        rw [if_pos hSpec, if_pos hReady]
      · have hReady : ¬SecondOutputReady A d capacity hK E hFit base α q x :=
          fun h => hSpec ⟨h.unused, h.spectators, h.report⟩
        rw [if_neg hSpec, if_neg hReady, show (0 : QState secondBodyWidth) = (fun _ => 0) from rfl, Steane.runLayered_zero]
    · rw [if_neg hLabel, if_neg (fun h => hLabel h.selector), Pi.zero_apply]
  · rw [if_neg hClean, if_neg (fun h => hClean h.clean)]

/-- Summing the actual second report computes the bounded effect on the
retained reference. The first ciphertext report is kept as an explicit outcome. -/
theorem secondResponse_effect (d : RoundBounds) (capacity : ℕ) (hK : d.source.k = 11)
    (packet : Str) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ capacity)
    (accept : Str → Bool) :
    (∑ b : Qubits (attachedSecond A d capacity hK.ge).outW.length,
      if accept (List.ofFn b) then
        bornWeight (project (attachedSecond A d capacity hK.ge).outW b (secondResponseState A d capacity hK packet a q))
        else 0) =
      expR (paddedProject E hReports (firstReportEquiv A d capacity a) φ)
        (nativeSeedEffect (sourceRefFits d hK) (questionCircuit secondLayout q ha) (fun y => accept (bodyReport y))) := by
  let α := firstReportEquiv A d capacity a
  let ψ := secondResponseState A d capacity hK packet a q
  let T := questionCircuit secondLayout q ha
  let e := sourceTestOutputBasis A d capacity hK E hFit base α q
  let testAmplitude (x : Qubits (scheduleWidth A d capacity)) :=
    if accept (bodyReport (secondBodyBasis A d capacity hK x)) then ‖ψ x‖ ^ 2 else 0
  rw [readout_weight _ ψ (fun b => accept (List.ofFn b))]
  simp_rw [attachedSecond_report A d capacity hK]
  change ∑ x, testAmplitude x = _
  have hSupport : (∑ x ∈ Finset.univ.map e, testAmplitude x) = ∑ x, testAmplitude x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hOutside : ¬SecondOutputReady A d capacity hK E hFit base α q x := by
      intro h
      obtain ⟨p, hp⟩ := (sourceTestOutputBasis_range A d capacity hK E hFit base α q x).mpr h
      exact hx (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, hp⟩)
    have hz : ψ x = 0 := by
      rw [show ψ x = _ from secondResponseState_apply A d capacity hK packet E hFit hReports base φ hFirst a q ha hc x,
        if_neg hOutside]
    simp [testAmplitude, hz]
  rw [← hSupport, Finset.sum_map, nativeSeedEffect, expR_gram, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  have hReady : SecondOutputReady A d capacity hK E hFit base α q (e (u, y)) :=
    (sourceTestOutputBasis_range A d capacity hK E hFit base α q (e (u, y))).mp ⟨(u, y), rfl⟩
  have he : (e (u, y) ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = u :=
    sourceTestOutputBasis_eval A d capacity hK E hFit base α q (u, y)
  have hy : secondBodyBasis A d capacity hK (e (u, y)) = y :=
    sourceTestOutputBasis_body A d capacity hK E hFit base α q (u, y)
  unfold testAmplitude
  rw [reportRows_mulVec, show ψ (e (u, y)) = _ from
      secondResponseState_apply A d capacity hK packet E hFit hReports base φ hFirst a q ha hc (e (u, y)),
    if_pos hReady, he, hy, nativeSeedMatrix_mulVec]
  cases h : accept (bodyReport y) <;> simp

end

end QSampVerif.HNTest.NativeMeasurement
