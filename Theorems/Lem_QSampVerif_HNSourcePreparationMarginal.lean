import Theorems.Lem_QSampVerif_HNSourceScheduleFirst
import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open HonestSourceEval
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Trace out the complementary wires, retaining the ordered reference. -/
def referenceMarginal {n k : ℕ} (w : Fin k ↪ Fin n) (D : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  let e := wireSubsetBasisEquiv w
  Matrix.of fun u v => ∑ s, D (e.symm (u, s)) (e.symm (v, s))

/-- Trace out the Eval data from a joint Eval/reference vector. -/
def evalReferenceMarginal {n k : ℕ} (φ : JVec n k) : Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun u v => ∑ y : Qubits n, φ (y, u) * star (φ (y, v))

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The entire source reference prefix, in the original ordered wire layout. -/
abbrev attachedReference (d : RoundBounds) (capacity : ℕ) : Fin d.source.k ↪ Fin (scheduleWidth A d capacity) :=
  (d.reference A).trans (firstBank A d capacity)

private abbrev observation (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (x : Qubits (scheduleWidth A d capacity)) : Qubits E.N :=
  (x ∘ firstBank A d capacity) ∘ d.evalInput A E hFit

private abbrev firstReady (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x : Qubits (scheduleWidth A d capacity)) : Prop :=
  freshSuffix A d capacity x ∧ d.sameSpectators A E hFit base (x ∘ firstBank A d capacity) ∧
    (x ∘ firstBank A d capacity) ∘ d.reportWires A = a

private def packReferenceSector (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    Qubits (scheduleWidth A d capacity) :=
  Steane.replaceBits (firstBank A d capacity) (fun _ => false)
    (Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) y)

private theorem packReferenceSector_first (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A))
    (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    packReferenceSector A d capacity E hFit base a y ∘ firstBank A d capacity =
      Steane.replaceBits (d.evalInput A E hFit) (Steane.replaceBits (d.reportWires A) base a) y := by
  funext i
  exact Steane.replaceBits_inside (firstBank A d capacity) (fun _ => false) _ i

private theorem packReferenceSector_observe (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    observation A d capacity E hFit (packReferenceSector A d capacity E hFit base a y) = y := by
  change (packReferenceSector A d capacity E hFit base a y ∘ firstBank A d capacity) ∘ d.evalInput A E hFit = y
  rw [packReferenceSector_first]
  funext i
  exact Steane.replaceBits_inside (d.evalInput A E hFit) _ y i

private theorem packReferenceSector_ready (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (y : Qubits E.N) :
    firstReady A d capacity E hFit base a (packReferenceSector A d capacity E hFit base a y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold packReferenceSector
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val = d.width A + j.val at hv
    have h := i.isLt
    omega
  · intro i he hr ha
    rw [packReferenceSector_first, Steane.replaceBits_outside _ _ _ _ he, Steane.replaceBits_outside _ _ _ _ ha]
  · rw [packReferenceSector_first]
    funext i
    change Steane.replaceBits (d.evalInput A E hFit) _ y (d.reportWires A i) = a i
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => d.eval_off_report A E hFit j i hj),
      Steane.replaceBits_inside]

private theorem observe_ref_only (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit)
    (hFit : E.N ≤ d.pipeline.data) (x y : Qubits (scheduleWidth A d capacity))
    (hOff : ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i) :
    observation A d capacity E hFit x = observation A d capacity E hFit y := by
  funext i
  apply hOff
  rintro ⟨j, he⟩
  exact d.eval_off_reference A E hFit i j ((firstBank A d capacity).injective he).symm

private theorem firstReady_ref_only (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x y : Qubits (scheduleWidth A d capacity))
    (hOff : ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i)
    (hx : firstReady A d capacity E hFit base a x) : firstReady A d capacity E hFit base a y := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine (hOff _ ?_).symm.trans (hx.1 j)
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change (d.reference A i).val = d.width A + j.val at hv
    have hi := (d.reference A i).isLt
    omega
  · intro j he hr ha
    exact (hx.2.1 j he hr ha).trans (hOff _ (fun ⟨i, hi⟩ => hr ⟨i, (firstBank A d capacity).injective hi⟩))
  · funext i
    refine (hOff _ ?_).symm.trans (congrFun hx.2.2 i)
    rintro ⟨j, hj⟩
    exact d.report_off_reference A i j ((firstBank A d capacity).injective hj).symm

private theorem firstReady_ext (d : RoundBounds) (capacity : ℕ) (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data)
    (base : Qubits (d.width A)) (a : Qubits d.pipeline.reports) (x y : Qubits (scheduleWidth A d capacity))
    (hx : firstReady A d capacity E hFit base a x) (hy : firstReady A d capacity E hFit base a y)
    (hData : observation A d capacity E hFit x = observation A d capacity E hFit y) :
    ∀ i, i ∉ Set.range (attachedReference A d capacity) → x i = y i := by
  intro i
  refine Fin.addCases (motive := fun z => z ∉ Set.range (attachedReference A d capacity) → x z = y z)
    (fun j hj => ?_) (fun j _ => (hx.1 j).trans (hy.1 j).symm) i
  change x (firstBank A d capacity j) = y (firstBank A d capacity j)
  have hr : ¬∃ l, d.reference A l = j := by
    rintro ⟨l, hl⟩
    exact hj ⟨l, congrArg (firstBank A d capacity) hl⟩
  by_cases he : ∃ l, d.evalInput A E hFit l = j
  · obtain ⟨l, rfl⟩ := he
    exact congrFun hData l
  by_cases ha : ∃ l, d.reportWires A l = j
  · obtain ⟨l, rfl⟩ := ha
    exact congrFun (hx.2.2.trans hy.2.2.symm) l
  exact (hx.2.1 j he hr ha).symm.trans (hy.2.1 j he hr ha)

private theorem afterFirstReport_reference_amplitude (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) (x : Qubits (scheduleWidth A d capacity)) :
    afterFirstReport A d capacity packet a x =
      if firstReady A d capacity E hFit base (firstReportEquiv A d capacity a) x then
        paddedProject E hReports (firstReportEquiv A d capacity a) φ
          (observation A d capacity E hFit x, x ∘ attachedReference A d capacity)
      else 0 := by
  let z := x ∘ firstBank A d capacity
  let α := firstReportEquiv A d capacity a
  let observed := paddedOutcome hReports (fun i => (z ∘ d.evalInput A E hFit) (E.outW.get i))
  rw [afterFirstReport_amplitude, hFirst (x ∘ firstBank A d capacity), evalReport_eq E _ hReports]
  by_cases hFresh : freshSuffix A d capacity x ∧ z ∘ d.reportWires A = α
  · rw [if_pos hFresh]
    by_cases hSpec : d.sameSpectators A E hFit base z
    · have hReady : firstReady A d capacity E hFit base α x := ⟨hFresh.1, hSpec, hFresh.2⟩
      rw [if_pos hReady, paddedProject]
      by_cases hEq : α = observed
      · have hr : z ∘ d.reportWires A = observed := hFresh.2.trans hEq
        rw [if_pos ⟨hSpec, hr⟩, if_pos hEq.symm]
        rfl
      · rw [if_neg (fun h => hEq (hFresh.2.symm.trans h.2)), if_neg (Ne.symm hEq)]
    · rw [if_neg (fun hh => hSpec hh.1), if_neg (fun hh => hSpec hh.2.1)]
  · rw [if_neg hFresh, if_neg (fun h => hFresh ⟨h.1, h.2.2⟩)]


/-- The retained physical density after each padded first report is exactly
the joint Eval density traced over the discarded Eval data. -/
theorem afterFirstReport_referenceMarginal (d : RoundBounds) (capacity : ℕ) (packet : Str)
    (E : EvalCircuit) (hFit : E.N ≤ d.pipeline.data) (hReports : E.outW.length ≤ d.pipeline.reports)
    (base : Qubits (d.width A)) (φ : JVec E.N d.source.k)
    (hFirst : ∀ z,
      runLayered (d.firstStep A).circ (loadX (d.firstStep A).inW (padEnc packet) (zeroState (d.width A))) z =
        if d.sameSpectators A E hFit base z ∧
            z ∘ d.reportWires A = evalReport E d.pipeline.reports (z ∘ d.evalInput A E hFit) then
          φ (z ∘ d.evalInput A E hFit, z ∘ d.reference A)
        else 0)
    (a : Qubits (attachedFirst A d capacity).outW.length) :
    let ψ := afterFirstReport A d capacity packet a
    referenceMarginal (attachedReference A d capacity) (Matrix.vecMulVec ψ (star ψ)) =
      evalReferenceMarginal (paddedProject E hReports (firstReportEquiv A d capacity a) φ) := by
  let α := firstReportEquiv A d capacity a
  let ψ := afterFirstReport A d capacity packet a
  let φa := paddedProject E hReports α φ
  let r := attachedReference A d capacity
  let F := wireSubsetBasisEquiv r
  let sector (y : Qubits E.N) := packReferenceSector A d capacity E hFit base α y
  let index (y : Qubits E.N) := (F (sector y)).2
  have hReady (y : Qubits E.N) : firstReady A d capacity E hFit base α (sector y) :=
    packReferenceSector_ready A d capacity E hFit base α y
  have hObs (y : Qubits E.N) : observation A d capacity E hFit (sector y) = y :=
    packReferenceSector_observe A d capacity E hFit base α y
  have hInj : Function.Injective index := by
    intro y z h
    have hOff (i : Fin (scheduleWidth A d capacity)) (hi : i ∉ Set.range r) :
        sector y i = sector z i := congrFun h ⟨i, hi⟩
    exact (hObs y).symm.trans ((observe_ref_only A d capacity E hFit _ _ hOff).trans (hObs z))
  let e : Qubits E.N ↪ ({i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool) := ⟨index, hInj⟩
  have hAt (y : Qubits E.N) (u : Qubits d.source.k) : ψ (F.symm (u, e y)) = φa (y, u) := by
    let x := F.symm (u, e y)
    have hx : F x = (u, e y) := F.apply_symm_apply _
    have hOff (i : Fin (scheduleWidth A d capacity)) (hi : i ∉ Set.range r) :
        sector y i = x i := (congrFun (congrArg Prod.snd hx) ⟨i, hi⟩).symm
    have hRef : x ∘ r = u := congrArg Prod.fst hx
    have hData : observation A d capacity E hFit x = y :=
      (observe_ref_only A d capacity E hFit _ _ hOff).symm.trans (hObs y)
    have hInside : firstReady A d capacity E hFit base α x :=
      firstReady_ref_only A d capacity E hFit base α _ _ hOff (hReady y)
    change ψ x = _
    rw [show ψ x = _ from afterFirstReport_reference_amplitude A d capacity packet E hFit hReports base φ hFirst a x,
      if_pos hInside, hData, hRef]
  have hOutside (s : {i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool)
      (hs : s ∉ Set.range e) (u : Qubits d.source.k) : ψ (F.symm (u, s)) = 0 := by
    let x := F.symm (u, s)
    have hx : F x = (u, s) := F.apply_symm_apply _
    have hEmpty : ¬firstReady A d capacity E hFit base α x := by
      intro hh
      let y := observation A d capacity E hFit x
      have hOff := firstReady_ext A d capacity E hFit base α (sector y) x
        (hReady y) hh (hObs y)
      apply hs
      refine ⟨y, funext fun i => ?_⟩
      exact (hOff i.1 i.property).trans (congrFun (congrArg Prod.snd hx) i)
    change ψ x = _
    rw [show ψ x = _ from afterFirstReport_reference_amplitude A d capacity packet E hFit hReports base φ hFirst a x,
      if_neg hEmpty]
  dsimp only
  ext u v
  let term (s : {i : Fin (scheduleWidth A d capacity) // i ∉ Set.range r} → Bool) :=
    ψ (F.symm (u, s)) * star (ψ (F.symm (v, s)))
  change (∑ s, term s) = ∑ y, φa (y, u) * star (φa (y, v))
  have hSum : (∑ s ∈ Finset.univ.map e, term s) = ∑ s, term s := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s _ hs
    have hs' : s ∉ Set.range e := by
      rintro ⟨y, rfl⟩
      exact hs (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, rfl⟩)
    unfold term
    rw [hOutside s hs' u, zero_mul]
  rw [← hSum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro y _
  simp only [term, hAt]

end

end QSampVerif.HNTest.NativeMeasurement
