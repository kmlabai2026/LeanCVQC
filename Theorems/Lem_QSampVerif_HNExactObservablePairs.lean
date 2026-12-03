import Theorems.Lem_QSampVerif_HNHonestMagicSquare

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- The exact operators of a pair jointly measured by the native probes. -/
structure CommutingObservablePair (p q : Observable 9) : Prop where
  squareP : observableMatrix p * observableMatrix p = 1
  squareQ : observableMatrix q * observableMatrix q = 1
  commute : Commute (observableMatrix p) (observableMatrix q)

def pairProjection (p q : Observable 9) (a b : Bool) : SourceOperator :=
  observableProjector q b * observableProjector p a

theorem pairProjection_hermitian (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    (pairProjection p q a b)ᴴ = pairProjection p q a b := by
  rw [pairProjection, Matrix.conjTranspose_mul, observableProjector_hermitian p a h.squareP,
    observableProjector_hermitian q b h.squareQ]
  exact (observableProjectors_commute p q a b h.commute).eq

theorem pairProjection_eigenP (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    observableMatrix p * pairProjection p q a b = answerSign a • pairProjection p q a b := by
  rw [pairProjection, ← Matrix.mul_assoc, (observable_commute_projector p q b h.commute).eq, Matrix.mul_assoc,
    observableProjector_eigen p a h.squareP, Matrix.mul_smul]

theorem pairProjection_eigenQ (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    observableMatrix q * pairProjection p q a b = answerSign b • pairProjection p q a b := by
  rw [pairProjection, ← Matrix.mul_assoc, observableProjector_eigen q b h.squareQ, Matrix.smul_mul]

theorem pairProjection_eigenProduct (p q : Observable 9) (h : CommutingObservablePair p q) (a b : Bool) :
    (observableMatrix p * observableMatrix q) * pairProjection p q a b =
      answerSign (xor a b) • pairProjection p q a b := by
  rw [Matrix.mul_assoc, pairProjection_eigenQ p q h a b, Matrix.mul_smul, pairProjection_eigenP p q h a b,
    smul_smul, mul_comm (answerSign b), answerSign_xor]

private theorem pairProjection_conflicting (p q : Observable 9) (h : CommutingObservablePair p q)
    (a b a' b' : Bool) (hDiff : a ≠ a' ∨ b ≠ b') :
    pairProjection p q a b * pairProjection p q a' b' = 0 := by
  rcases hDiff with ha | hb
  · exact matrix_eigen_conflict (observableMatrix p) _ _ a a'
      (adjoint_eigen _ _ a (observable_hermitian_of_square p h.squareP) (pairProjection_hermitian p q h a b)
        (pairProjection_eigenP p q h a b)) (pairProjection_eigenP p q h a' b') ha
  · exact matrix_eigen_conflict (observableMatrix q) _ _ b b'
      (adjoint_eigen _ _ b (observable_hermitian_of_square q h.squareQ) (pairProjection_hermitian p q h a b)
        (pairProjection_eigenQ p q h a b)) (pairProjection_eigenQ p q h a' b') hb

private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

abbrev reportBit (x : Qubits secondBodyWidth) (j : Fin 9) : Bool := x (secondLayout.report j)

theorem take_pair (x : Qubits secondBodyWidth) :
    (bodyReport x).take 2 = [reportBit x 0, reportBit x 1] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 2 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

theorem take_single (x : Qubits secondBodyWidth) :
    (bodyReport x).take 1 = [reportBit x 0] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

theorem idealSamePairObservables_perfect (p q : Observable 9) (hPair : CommutingObservablePair p q)
    (h : (sameQuestionTrial (.joint [p, q])).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (.joint [p, q])) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  change (bodyReport x).take 2 ≠ (bodyReport y).take 2 at hDiff
  rw [take_pair, take_pair] at hDiff
  have hn : reportBit y 0 ≠ reportBit x 0 ∨ reportBit y 1 ≠ reportBit x 1 := by
    by_contra! he
    exact hDiff (by rw [he.1, he.2])
  let C := questionCircuit secondLayout (.joint [p, q]) (by change 2 ≤ 9; decide)
  let U := nativeSeedMatrix basisBodyFit C
  let P := pairProjection p q (reportBit x 0) (reportBit x 1)
  let Q := pairProjection p q (reportBit y 0) (reportBit y 1)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ dataPrefix) (y ∘ dataPrefix) P Q
    (observableReadoutClean [(0, p), (1, q)] x) (observableReadoutClean [(0, p), (1, q)] y)
    (twoObservable_matrix p q _ x) (twoObservable_matrix p q _ y)]
  rw [show Pᴴ = P from pairProjection_hermitian p q hPair _ _,
    show Q * P = 0 from pairProjection_conflicting p q hPair _ _ _ _ hn,
    Matrix.zero_apply, mul_zero, ite_self]

/-- Any literal pair/single check whose failing outcomes have conflicting
eigenvalues has perfect completeness on the fixed native EPR responses. -/
theorem idealPairSingle_of_projection (p q r : Observable 9) (hPair : CommutingObservablePair p q)
    (t : Trial 9) (h : t.WithinFrame) (hFirst : t.first = .joint [p, q]) (hSecond : t.second = .small r)
    (hRule : ∀ x y : Qubits secondBodyWidth, t.acceptsReport (bodyReport x) (bodyReport y) = false →
      ∃ b : Bool, b ≠ reportBit y 0 ∧
        observableMatrix r * pairProjection p q (reportBit x 0) (reportBit x 1) =
          answerSign b • pairProjection p q (reportBit x 0) (reportBit x 1)) :
    idealSourceTrialScore t h = 1 := by
  obtain ⟨u, v, rule⟩ := t
  change u = .joint [p, q] at hFirst
  change v = .small r at hSecond
  subst u
  subst v
  let t : Trial 9 := ⟨.joint [p, q], .small r, rule⟩
  let C := questionCircuit secondLayout (.joint [p, q]) (by change 2 ≤ 9; decide)
  let D := questionCircuit secondLayout (.small r) (by change 1 ≤ 9; decide)
  let U := nativeSeedMatrix basisBodyFit C
  let V := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  unfold idealSourceTrialScore
  rw [← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 := by
      let J := pairProjection p q (reportBit x 0) (reportBit x 1)
      let K := observableProjector r (reportBit y 0)
      obtain ⟨b, hb, hE⟩ := hRule x y (Bool.eq_false_of_not_eq_true hAccept)
      have hNeg : answerSign (reportBit y 0) * answerSign b = -1 := by
        generalize reportBit y 0 = d at hb ⊢
        cases d <;> cases b <;> first | contradiction | norm_num [answerSign]
      rw [eprOutput_selected c U V x y (x ∘ dataPrefix) (y ∘ dataPrefix) J K
        (observableReadoutClean [(0, p), (1, q)] x) (observableReadoutClean [(0, r)] y)
        (twoObservable_matrix p q _ x) (smallObservable_matrix r _ y)]
      have h0 : K * Jᴴ = 0 := by
        have hJ : Jᴴ = J := pairProjection_hermitian p q hPair _ _
        have hE' : observableMatrix r * J = answerSign b • J := hE
        change observableProjector r (reportBit y 0) * Jᴴ = _
        rw [hJ, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          hE', smul_smul, hNeg, neg_one_smul, add_neg_cancel, smul_zero]
      rw [h0, Matrix.zero_apply, mul_zero, ite_self]
    simp [hz]

/-- Exchanging the two ideal EPR measurements preserves the same outcome
distribution with the order of the reports exchanged. -/
def flipTrial (t : Trial 9) : Trial 9 := ⟨t.second, t.first, fun a b => t.check b a⟩

theorem flipTrial_acceptsReport (t : Trial 9) (a b : Str) :
    (flipTrial t).acceptsReport b a = t.acceptsReport a b := by
  unfold Trial.acceptsReport Trial.accepts flipTrial
  dsimp only
  by_cases h₁ : t.first.answerBits ≤ a.length <;> simp [h₁]

theorem flipTrial_score (t : Trial 9) (h : t.WithinFrame) :
    idealSourceTrialScore (flipTrial t) ⟨h.2, h.1⟩ = idealSourceTrialScore t h := by
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1)
  let V := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hEpr (x y : Qubits secondBodyWidth) : eprOutput c V U x y = star (eprOutput c U V y x) := by
    have hc : star c = c := by simp only [c, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [eprOutput_apply, eprOutput_apply, star_mul, hc, star_sum]
    rw [mul_comm _ c]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [star_mul, star_star]
  change (∑ y : Qubits secondBodyWidth, ∑ x : Qubits secondBodyWidth,
    if (flipTrial t).acceptsReport (bodyReport y) (bodyReport x) then ‖eprOutput c V U x y‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
      if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0
  rw [Finset.sum_comm]
  simp_rw [flipTrial_acceptsReport, hEpr, norm_star]

theorem idealSinglePair_of_projection (p q r : Observable 9) (hPair : CommutingObservablePair p q)
    (t : Trial 9) (h : t.WithinFrame) (hFirst : t.first = .small r) (hSecond : t.second = .joint [p, q])
    (hRule : ∀ x y : Qubits secondBodyWidth, t.acceptsReport (bodyReport y) (bodyReport x) = false →
      ∃ b : Bool, b ≠ reportBit y 0 ∧
        observableMatrix r * pairProjection p q (reportBit x 0) (reportBit x 1) =
          answerSign b • pairProjection p q (reportBit x 0) (reportBit x 1)) :
    idealSourceTrialScore t h = 1 := by
  rw [← flipTrial_score t h]
  apply idealPairSingle_of_projection p q r hPair (flipTrial t) ⟨h.2, h.1⟩ hSecond hFirst
  intro x y hBad
  exact hRule x y (by simpa only [flipTrial_acceptsReport] using hBad)

end

end QSampVerif.HNTest.NativeMeasurement
