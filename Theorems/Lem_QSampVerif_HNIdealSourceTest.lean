import Theorems.Lem_QSampVerif_HNHonestFirstRun
import Theorems.Lem_QSampVerif_HNIdealReportMass

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval NativeFiniteChoice
open scoped Matrix Classical ComplexOrder

noncomputable section

private def aliceBody (cap : ℕ) : Fin secondBodyWidth ↪ Fin (aliceWidth cap) :=
  (bodyWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap)

private def selectorBasis (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) : Qubits (secondCoreWidth cap) :=
  Steane.replaceBits (bodyWire secondBodyWidth (questionWires cap))
    (Steane.replaceBits (selectorWire secondBodyWidth (questionWires cap)) (fun _ => false)
      (BoundedStackExecution.paddedBank cap q.code)) a

/-- Place one surviving Alice output sector in the full circuit basis.
The label is fixed by the public question and all workspace outside the
computational body is zero. -/
def aliceOutputBasis (cap : ℕ) (q : Question 9) : Qubits secondBodyWidth ↪ Qubits (aliceWidth cap) where
  toFun a := Steane.replaceBits (alicePlacement cap) (fun _ => false)
    (selectorBasis cap q a)
  inj' a b hab := by
    funext i
    have he := congrFun hab (aliceBody cap i)
    change Steane.replaceBits _ _ _ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) =
      Steane.replaceBits _ _ _ (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) at he
    simpa only [Steane.replaceBits_inside, selectorBasis] using he

private theorem aliceOutputBasis_body (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) :
    aliceOutputBasis cap q a ∘ aliceBody cap = a := by
  funext i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (selectorBasis cap q a)
    (alicePlacement cap (bodyWire secondBodyWidth (questionWires cap) i)) = a i
  rw [Steane.replaceBits_inside, selectorBasis, Steane.replaceBits_inside]

private theorem aliceOutputBasis_selector (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) :
    aliceOutputBasis cap q a ∘ (selectorWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap) =
      BoundedStackExecution.paddedBank cap q.code := by
  funext i
  let k := questionWires cap
  let z := selectorWire secondBodyWidth k i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (selectorBasis cap q a)
    (alicePlacement cap z) = _
  rw [Steane.replaceBits_inside, selectorBasis, Steane.replaceBits_outside, Steane.replaceBits_inside]
  rintro ⟨j, hj⟩
  have hv := congrArg Fin.val hj
  change k + j.val = i.val at hv
  have hi := i.isLt
  omega

private theorem aliceOutputBasis_clean (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth) (i : Fin (questionWires cap)) :
    aliceOutputBasis cap q a (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)) = false := by
  let k := questionWires cap
  let z := cleanWire secondBodyWidth k i
  change Steane.replaceBits (alicePlacement cap) (fun _ => false) (selectorBasis cap q a)
    (alicePlacement cap z) = _
  rw [Steane.replaceBits_inside, selectorBasis, Steane.replaceBits_outside, Steane.replaceBits_outside]
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change j.val = k + secondBodyWidth + i.val at hv
    have hi := j.isLt
    omega
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    change k + j.val = k + secondBodyWidth + i.val at hv
    have hj := j.isLt
    omega

private theorem aliceOutputBasis_off (cap : ℕ) (q : Question 9) (a : Qubits secondBodyWidth)
    (i : Fin (aliceWidth cap)) (hi : ¬∃ j, alicePlacement cap j = i) :
    aliceOutputBasis cap q a i = false :=
  Steane.replaceBits_outside (alicePlacement cap) (fun _ => false) (selectorBasis cap q a) i hi

private theorem aliceOutputBasis_characterize (cap : ℕ) (q : Question 9) (x : Qubits (aliceWidth cap))
    (hOutside : ∀ i, (¬∃ j, alicePlacement cap j = i) → x i = false)
    (hClean : ∀ i, x (alicePlacement cap (cleanWire secondBodyWidth (questionWires cap) i)) = false)
    (hSelector : x ∘ (selectorWire secondBodyWidth (questionWires cap)).trans (alicePlacement cap) =
      BoundedStackExecution.paddedBank cap q.code) :
    aliceOutputBasis cap q (x ∘ aliceBody cap) = x := by
  funext i
  by_cases hi : ∃ j, alicePlacement cap j = i
  · obtain ⟨j, rfl⟩ := hi
    rcases selector_body_clean_cover secondBodyWidth (questionWires cap) j with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]
      exact (congrFun (aliceOutputBasis_selector cap q (x ∘ aliceBody cap)) u).trans (congrFun hSelector u).symm
    · rw [← hu]
      exact congrFun (aliceOutputBasis_body cap q (x ∘ aliceBody cap)) u
    · rw [← hu, aliceOutputBasis_clean, hClean]
  · rw [aliceOutputBasis_off _ _ _ _ hi, hOutside i hi]

private theorem aliceIdeal_body_run (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (a : Qubits secondBodyWidth)
    (ψ : JVec 11 11) (ref : Qubits 11) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (aliceOutputBasis cap q a, ref) =
      runLayered (conjugateNativeCircuit (questionCircuit secondLayout q ha))
        (auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun j => ψ (j, ref))) a := by
  let x := aliceOutputBasis cap q a
  have h := aliceIdeal_run cap frame hFrame q ha hc hf ψ x ref (aliceOutputBasis_off cap q a)
  dsimp only at h
  rw [state_apply] at h
  have hClean : ∀ i, (x ∘ alicePlacement cap) (cleanWire secondBodyWidth (questionWires cap) i) = false :=
    aliceOutputBasis_clean cap q a
  have hSel : (x ∘ alicePlacement cap) ∘ selectorWire secondBodyWidth (questionWires cap) =
      BoundedStackExecution.paddedBank cap q.code := aliceOutputBasis_selector cap q a
  have hBody : (x ∘ alicePlacement cap) ∘ bodyWire secondBodyWidth (questionWires cap) = a :=
    aliceOutputBasis_body cap q a
  rw [if_pos hClean, hSel, if_pos rfl, hBody] at h
  let ψₐ := auxiliarySeed (by decide : 11 ≤ secondBodyWidth) (fun j => ψ (j, ref))
  have hConj := congrFun (conjugateNativeCircuit_run (questionCircuit secondLayout q ha) (fun z => star (ψₐ z))) a
  simp only [star_star] at hConj
  exact h.trans hConj.symm

private theorem aliceIdeal_outside_body (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (x : Qubits (aliceWidth cap))
    (hx : x ∉ Set.range (aliceOutputBasis cap q)) (ψ : JVec 11 11) (ref : Qubits 11) :
    let C := aliceCircuit cap frame hFrame
    liftRun C.circ (initIdeal C (q.fixedCode frame) ψ) (x, ref) = 0 := by
  by_cases hOutside : ∀ i, (¬∃ j, alicePlacement cap j = i) → x i = false
  · have h := aliceIdeal_run cap frame hFrame q ha hc hf ψ x ref hOutside
    dsimp only at h
    rw [state_apply] at h
    by_cases hClean : ∀ i, (x ∘ alicePlacement cap) (cleanWire secondBodyWidth (questionWires cap) i) = false
    · rw [if_pos hClean] at h
      have hSel : (x ∘ alicePlacement cap) ∘ selectorWire secondBodyWidth (questionWires cap) ≠
          BoundedStackExecution.paddedBank cap q.code :=
        fun hs => hx ⟨x ∘ aliceBody cap, aliceOutputBasis_characterize cap q x hOutside hClean hs⟩
      rw [if_neg hSel] at h
      exact h
    · rwa [if_neg hClean] at h
  · push Not at hOutside
    obtain ⟨i, hi, hx⟩ := hOutside
    exact aliceIdeal_off_placement cap frame hFrame q ψ x ref i (not_exists.mpr hi)
      (Bool.eq_true_of_not_eq_false hx)

/-- The report from a twenty-two-wire measurement body consists of the
nine outcomes in physical order. -/
def bodyReport (a : Qubits secondBodyWidth) : Str := List.ofFn (a ∘ secondLayout.report)

private theorem aliceOutput_report (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (a : Qubits secondBodyWidth) :
    List.ofFn (fun j => aliceOutputBasis cap q a ((aliceCircuit cap frame hFrame).outW.get j)) = bodyReport a := by
  unfold bodyReport
  let outW := List.ofFn (aliceReport cap)
  let x := aliceOutputBasis cap q a
  change (List.ofFn fun j => x (outW.get j)) = _
  calc
    _ = (List.ofFn outW.get).map x := (List.map_ofFn ..).symm
    _ = outW.map x := congrArg (List.map x) (List.ofFn_get outW)
    _ = _ := by
      change (List.ofFn (aliceReport cap)).map x = _
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun j => congrFun (aliceOutputBasis_body cap q a) (secondLayout.report j))

/-- The fixed source circuit, under the exact QFHE ideal semantics, and the
native Bob response have the joint weight given by their small EPR overlap. -/
theorem aliceIdeal_nativeSeed (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (B : Layered secondBodyWidth)
    (accept : Str → Qubits secondBodyWidth → Bool) :
    let C := aliceCircuit cap frame hFrame
    let hk : 11 ≤ secondBodyWidth := by decide
    let U := nativeSeedMatrix hk (questionCircuit secondLayout q ha)
    let V := nativeSeedMatrix hk B
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    idealTest C (q.fixedCode frame) (sourceEPR 11) (fun u => nativeSeedEffect hk B (accept u)) =
      ∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
        if accept (bodyReport a) b then ‖eprOutput c U V b a‖ ^ 2 else 0 := by
  dsimp only
  rw [idealTest_nativeSeedEffect (aliceCircuit cap frame hFrame) (q.fixedCode frame) (sourceEPR 11)
    (by decide : 11 ≤ secondBodyWidth) B accept]
  let e := aliceOutputBasis cap q
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  let hk : 11 ≤ secondBodyWidth := by decide
  let f (x : Qubits (aliceWidth cap)) := ∑ b : Qubits secondBodyWidth,
    if accept (List.ofFn fun j => x (C.outW.get j)) b then
      ‖runLayered B (auxiliarySeed hk (fun i => φ (x, i))) b‖ ^ 2 else 0
  let image := Finset.univ.map e
  have hSum : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range e := by
      rintro ⟨a, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    have hφ : (fun i => φ (x, i)) = 0 := by
      funext i
      exact aliceIdeal_outside_body cap frame hFrame q ha hc hf x hNot (sourceEPR 11) i
    unfold f
    rw [hφ, ← nativeSeedMatrix_mulVec, Matrix.mulVec_zero]
    apply Finset.sum_eq_zero
    intro b _
    split <;> simp
  change (∑ x, f x) = _
  rw [← hSum, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [aliceOutput_report cap frame hFrame q a]
  have hφ : (fun i => φ (e a, i)) = fun i =>
      runLayered (conjugateNativeCircuit (questionCircuit secondLayout q ha))
        (auxiliarySeed hk (fun j => sourceEPR 11 (j, i))) a :=
    funext (aliceIdeal_body_run cap frame hFrame q ha hc hf a (sourceEPR 11))
  rw [hφ]
  rw [nativeEPR_run hk hk]

/-- Both test and preparation use this ordered classical-output circuit. -/
def sourceCircuit : COCircuit :=
  aliceCircuit questionCap (Question.frameWidth 9) (by
    change questionCap ≤ 2 * questionCap
    omega)

theorem sourceCircuit_valid : sourceCircuit.Valid :=
  aliceCircuit_valid _ _ _

/-- Bob's second response is a valid reference-register effect for every
possible decrypted first report. -/
def sourceReferenceEffect (t : Trial 9) (h : t.WithinFrame) (u : Str) :
    Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
    (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
    (fun b => t.acceptsReport u (bodyReport b))

theorem sourceReferenceEffect_bounded (t : Trial 9) (h : t.WithinFrame) (u : Str) :
    (sourceReferenceEffect t h u).PosSemidef ∧ (1 - sourceReferenceEffect t h u).PosSemidef :=
  nativeSeedEffect_bounded _ _ _

/-- The paper's two-sided ideal test evaluated on the concrete native
instruments, with both plaintext reports clipped by the trial's public sizes. -/
def idealSourceTrialScore (t : Trial 9) (h : t.WithinFrame) : ℝ :=
  let hk : 11 ≤ secondBodyWidth := by decide
  let a := nativeSeedMatrix hk (questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1)
  let b := nativeSeedMatrix hk (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c a b y x‖ ^ 2 else 0

theorem sourceIdealTest_eq (t : Trial 9) (h : t.WithinFrame) :
    idealTest sourceCircuit (t.first.fixedCode (Question.frameWidth 9)) (sourceEPR 11)
      (sourceReferenceEffect t h) = idealSourceTrialScore t h :=
  aliceIdeal_nativeSeed _ _ _ t.first (secondQuestion_fits _ h.1).1 (secondQuestion_fits _ h.1).2
    (t.first.code_fits_of_jointSize h.1) _ _

/-- QFHE correctness transfers every concrete ideal source test to its
homomorphic CQ experiment, including the exact second measurement effect. -/
theorem sourceRealTest_close (S : QFHEScheme) (κ L : ℕ) (σ ε : ℝ)
    (hCorrect : S.CorrectWithin κ L σ ε) (hDepth : depth sourceCircuit.circ ≤ L)
    (hSize : (sourceCircuit.size : ℝ) ≤ σ) (t : Trial 9) (h : t.WithinFrame) :
    |S.realTest κ L sourceCircuit (t.first.fixedCode (Question.frameWidth 9)) (sourceEPR 11)
      (sourceReferenceEffect t h) - idealSourceTrialScore t h| ≤ ε := by
  have hMsg : (t.first.fixedCode (Question.frameWidth 9)).length = sourceCircuit.inW.length := by
    rw [t.first.fixedCode_length _ (t.first.code_fits_of_jointSize h.1)]
    exact (aliceCircuit_input_length _ _ _).symm
  rw [← sourceIdealTest_eq t h]
  exact hCorrect sourceCircuit sourceCircuit_valid hDepth hSize _ hMsg 11 (sourceEPR 11)
    (sourceEPR_normalized 11) _ (sourceReferenceEffect_bounded t h)

/-- The unnormalized reference state of the fixed honest first circuit,
conditioned on a particular full plaintext report. -/
def aliceReportDensity (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (y : Str) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  Matrix.of fun i j => ∑ x : Qubits C.N,
    if List.ofFn (fun k => x (C.outW.get k)) = y then φ (x, i) * star (φ (x, j)) else 0

/-- The physical first report steers to its exact effect on the retained
EPR bank, with the original subnormalized branch mass. -/
theorem aliceReportDensity_eq (cap frame : ℕ) (hFrame : frame ≤ questionWires cap)
    (q : Question 9) (ha : q.answerBits ≤ 9) (hc : q.code.length ≤ cap)
    (hf : 2 * q.code.length + 1 ≤ frame) (y : Str) :
    aliceReportDensity cap frame hFrame q y =
      ((2 : ℂ)⁻¹ ^ 11) • nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
        (questionCircuit secondLayout q ha)
        (fun b => decide (bodyReport b = y)) := by
  let e := aliceOutputBasis cap q
  let C := aliceCircuit cap frame hFrame
  let φ := liftRun C.circ (initIdeal C (q.fixedCode frame) (sourceEPR 11))
  let hk : 11 ≤ secondBodyWidth := by decide
  let A := questionCircuit secondLayout q ha
  let U := nativeSeedMatrix hk A
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  ext i j
  let f (x : Qubits C.N) : ℂ :=
    if List.ofFn (fun k => x (C.outW.get k)) = y then φ (x, i) * star (φ (x, j)) else 0
  let image := Finset.univ.map e
  have hSum : (∑ x ∈ image, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    have hNot : x ∉ Set.range e := by
      rintro ⟨a, rfl⟩
      exact hx (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    have hφ : φ (x, i) = 0 :=
      aliceIdeal_outside_body cap frame hFrame q ha hc hf x hNot (sourceEPR 11) i
    unfold f
    rw [hφ, zero_mul]
    split <;> rfl
  have hNorm : c * star c = (2 : ℂ)⁻¹ ^ 11 := by
    have hReal : star c = c := by
      simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [hReal, ← pow_two]
    unfold c
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← Complex.ofReal_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hDensity : aliceReportDensity cap frame hFrame q y i j = ∑ x, f x := rfl
  rw [hDensity, ← hSum, Finset.sum_map]
  simp only [nativeSeedEffect, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aliceOutput_report cap frame hFrame q a]
  have hφ (s : Qubits 11) : φ (e a, s) = c * star (U a s) :=
    (aliceIdeal_body_run cap frame hFrame q ha hc hf a (sourceEPR 11) s).trans (nativeEPR_first hk A a s)
  rw [hφ i, hφ j]
  by_cases hy : bodyReport a = y
  · simp only [reportRows, Matrix.of_apply, decide_eq_true_eq, if_pos hy, star_mul, star_star, ← hNorm]
    ring
  · simp [reportRows, hy]

def sourceReportDensity (q : Question 9) (y : Str) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  aliceReportDensity questionCap (Question.frameWidth 9) (by
    change questionCap ≤ 2 * questionCap
    omega) q y

theorem sourceReportDensity_eq (q : Question 9) (h : q.jointSize ≤ 3) (y : Str) :
    sourceReportDensity q y =
      ((2 : ℂ)⁻¹ ^ 11) • nativeSeedEffect (by decide : 11 ≤ secondBodyWidth)
        (questionCircuit secondLayout q (secondQuestion_fits _ h).1) (fun b => decide (bodyReport b = y)) :=
  aliceReportDensity_eq _ _ _ q (secondQuestion_fits _ h).1 (secondQuestion_fits _ h).2
    (q.code_fits_of_jointSize h) y

end

end QSampVerif.HNTest.NativeMeasurement
