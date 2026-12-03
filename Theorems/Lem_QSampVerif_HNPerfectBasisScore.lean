import Theorems.Lem_QSampVerif_HNHonestCHSHScore

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def bankBit (a : Qubits 11) (i : Fin 9) : Bool :=
  a (Fin.castLEEmb (by decide : 9 ≤ 11) i)

private theorem bodyReport_length (a : Qubits secondBodyWidth) : (bodyReport a).length = 9 :=
  List.length_ofFn

private theorem basisOutcome_bit (a : Qubits 11) (i : Fin 9) :
    (bodyReport (basisOutcome a)).getD i.val false = bankBit a i := by
  rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

private theorem basisTrial_acceptsReport (u v : Basis 9) (check : Str → Str → Bool) (a b : Qubits 11) :
    (⟨.basis u, .basis v, check⟩ : Trial 9).acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) =
      check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) := by
  let x := bodyReport (basisOutcome a)
  let y := bodyReport (basisOutcome b)
  have hx : x.length = 9 := bodyReport_length _
  have hy : y.length = 9 := bodyReport_length _
  change (decide ((x.take 9).length = 9 ∧ (y.take 9).length = 9) && check (x.take 9) (y.take 9)) = check x y
  rw [(List.take_eq_self_iff x).mpr hx.le, (List.take_eq_self_iff y).mpr hy.le]
  simp only [hx, hy]
  rfl

private theorem matrixEPRWeight_same_of_different (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (a b : Bool) (h : a ≠ b) : matrixEPRWeight U U a b = 0 := by
  have hu' := mul_eq_one_comm.mp hU
  rw [matrixEPRWeight, hu', Matrix.one_apply_ne h.symm, norm_zero, zero_pow (by decide), mul_zero]

/-- Any two-basis trial whose rule follows from all shared axes agreeing has
perfect completeness for the actual native strategy. -/
theorem idealBasisTrial_perfect (u v : Basis 9) (check : Str → Str → Bool)
    (h : (⟨.basis u, .basis v, check⟩ : Trial 9).WithinFrame)
    (hCheck : ∀ a b : Qubits 11,
      (∀ i : Fin 9, axes u i = axes v i → bankBit a i = bankBit b i) →
      check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) = true) :
    idealSourceTrialScore (⟨.basis u, .basis v, check⟩ : Trial 9) h = 1 := by
  let t : Trial 9 := ⟨.basis u, .basis v, check⟩
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let W j := matrixEPRWeight (basisLocal u j) (basisLocal v j)
  change (∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport a) (bodyReport b) then ‖eprOutput c U V b a‖ ^ 2 else 0) = _
  rw [basisPair_born u v t.acceptsReport]
  have hm (a b : Qubits 11) :
      (if t.acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) then
        ∏ j : Fin 11, W j (a j) (b j) else 0) = ∏ j : Fin 11, W j (a j) (b j) := by
    rw [basisTrial_acceptsReport u v check]
    by_cases hTag : ∀ i : Fin 9, axes u i = axes v i → bankBit a i = bankBit b i
    · rw [if_pos (hCheck a b hTag)]
    · push Not at hTag
      obtain ⟨i, hi, hneq⟩ := hTag
      let j : Fin 11 := Fin.castLEEmb (by decide : 9 ≤ 11) i
      have hU : basisLocal u j = bobLocalMeasurement (axes u i) := basisLocal_bank u i
      have hV : basisLocal v j = bobLocalMeasurement (axes v i) := basisLocal_bank v i
      have hZero : (∏ j : Fin 11, W j (a j) (b j)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        unfold W
        rw [hU, hV, hi]
        exact matrixEPRWeight_same_of_different _ (bobLocalMeasurement_unitary _) _ _ hneq
      rw [hZero]
      simp
  have hAll (j : Fin 11) : (∑ r : Bool × Bool, W j r.1 r.2) = 1 :=
    matrixEPRWeight_normalized _ _ (basisLocal_unitary u j) (basisLocal_unitary v j)
  have hNorm := product_filter_one W 0 (fun _ _ => true) (fun j _ => hAll j)
  simp only [if_true] at hNorm
  conv_lhs =>
    enter [2, a, 2, b]
    rw [hm]
  exact hNorm.trans (hAll 0)

/-- Agreement on the overlap of the pure and mixed source axes is perfect. -/
theorem idealMixedBasis_perfect (w : Axis) (ww : Fin 9 → Axis) (h : (mixedBasis w ww).WithinFrame) :
    idealSourceTrialScore (mixedBasis w ww) h = 1 := by
  apply idealBasisTrial_perfect
  intro a b hab
  apply decide_eq_true
  intro i hi
  have h := hab i hi.symm
  change (bodyReport (basisOutcome a)).getD i.val false =
    (bodyReport (basisOutcome b)).getD i.val false
  rw [basisOutcome_bit, basisOutcome_bit]
  exact h

private theorem idealEqualBasis_perfect (u : Basis 9)
    (h : (⟨.basis u, .basis u, fun a b => a == b⟩ : Trial 9).WithinFrame) :
    idealSourceTrialScore (⟨.basis u, .basis u, fun a b => a == b⟩ : Trial 9) h = 1 := by
  apply idealBasisTrial_perfect
  intro a b hab
  apply beq_iff_eq.mpr
  rw [basisOutcome_report, basisOutcome_report]
  exact congrArg List.ofFn (funext fun i => hab i rfl)

theorem idealMixedBasis_wrapper_perfect (w : Axis) (ww : Fin 9 → Axis) (c m : Bool)
    (h : (wrapConsistency (mixedBasis w ww) c m).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (mixedBasis w ww) c m) h = 1 := by
  cases c
  · exact idealMixedBasis_perfect w ww h
  · cases m
    · exact idealEqualBasis_perfect (.pure w) h
    · exact idealEqualBasis_perfect (.mixed ww) h

theorem sourceTrial_mixed3_ideal (c : SourceTestCoins) (h : c.item = 3) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  let w := if c.selectBit then F else G
  have hTrial : sourceTrial c = wrapConsistency (mixedBasis w (alternatingGF 9))
      c.consistent c.secondMarginal := by
    simp [sourceTrial, cliffordTrial, h]
    rfl
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame, idealSourceTrialScore q h = 1)
    (idealMixedBasis_wrapper_perfect w (alternatingGF 9) c.consistent c.secondMarginal)
    hTrial.symm (cliffordTrial_withinFrame c)

theorem sourceTrial_mixed5_ideal (c : SourceTestCoins) (h : c.item = 5) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have hTrial : sourceTrial c = wrapConsistency (mixedBasis c.pureAxis c.mixed)
      c.consistent c.secondMarginal := by
    simp [sourceTrial, cliffordTrial, h]
    rfl
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame, idealSourceTrialScore q h = 1)
    (idealMixedBasis_wrapper_perfect c.pureAxis c.mixed c.consistent c.secondMarginal)
    hTrial.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement
