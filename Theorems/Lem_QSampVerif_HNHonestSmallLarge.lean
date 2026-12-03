import Theorems.Lem_QSampVerif_HNParityWithAuxiliaries
import Theorems.Lem_QSampVerif_HNHonestBellScores

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private abbrev bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

private abbrev parityProbe : ControlledWordLayout observableWidth secondBodyWidth := secondLayout.slot 0

private def parityLabel (w : Basis 9) (m : Qubits 9) : Observable 9 := .small (.parity (w, m))

private theorem probe_for_parity (w : Basis 9) (m : Qubits 9)
    (h : (Question.small (parityLabel w m)).answerBits ≤ 9) :
    questionCircuit secondLayout (.small (parityLabel w m)) h =
      wordMeasurement parityProbe (observableWord (parityLabel w m)) := by
  simp [questionCircuit, jointCircuit, List.finRange_succ, List.finRange_zero]

private theorem parity_word_placement (w : Basis 9) (m : Qubits 9) :
    [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] =
      Steane.embedCircuit (Fin.castLEEmb (by decide : 9 ≤ secondBodyWidth)) [parityWord (w, m)] := by
  unfold Steane.embedCircuit
  change [(List.map (Steane.embedInstr sourceData) (parityWord (w, m))).map (Steane.embedInstr parityProbe.data)] =
    [(parityWord (w, m)).map (Steane.embedInstr (Fin.castLEEmb (by decide : 9 ≤ secondBodyWidth)))]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

private theorem placed_parity_coefficient (w : Basis 9) (m : Qubits 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)] x i =
      auxiliarySeed basisBodyFit (fun y => parityWithAux w m y i) x := by
  rw [parity_word_placement, nativeSeedMatrix_apply]
  rw [runEmbedded_auxiliarySeed (by decide : 9 ≤ 11) basisBodyFit]
  congr 1
  funext y
  exact parityWithAux_native w m y i

private theorem basisParity_overlap_measured (w : Basis 9) (m : Qubits 9) (c : ℂ)
    (v : Qubits 11) (x : Qubits secondBodyWidth) :
    let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
    let U := nativeSeedMatrix basisBodyFit [(observableWord (parityLabel w m)).map (Steane.embedInstr parityProbe.data)]
    eprOutput c U V (basisOutcome v) x =
      answerSign (dotBits (v ∘ bankPrefix) m) *
        eprOutput c (nativeSeedMatrix basisBodyFit []) V (basisOutcome v) x := by
  dsimp only
  rw [eprOutput_apply, eprOutput_apply]
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
  let o := basisOutcome v
  let a := x ∘ dataPrefix
  have hInit (i : Qubits 11) :
      nativeSeedMatrix basisBodyFit [] x i = auxiliarySeed basisBodyFit (Pi.single i 1) x :=
    nativeSeedMatrix_apply basisBodyFit [] x i
  simp_rw [placed_parity_coefficient w m x, hInit]
  unfold auxiliarySeed
  by_cases hClean : ∀ j : Fin secondBodyWidth, 11 ≤ j.val → x j = false
  · have hHermitian (i : Qubits 11) : star (parityWithAux w m a i) = parityWithAux w m i a :=
      congrFun (congrFun (parityWithAux_hermitian w m) i) a
    have hDelta (i : Qubits 11) : star ((Pi.single i 1 : QState 11) a) = if a = i then 1 else 0 := by
      by_cases he : a = i
      · subst i
        simp
      · simp [he, Pi.single]
    simp only [if_pos hClean]
    change c * (∑ i, V o i * star (parityWithAux w m a i)) =
      answerSign (dotBits (v ∘ bankPrefix) m) * (c * ∑ i, V o i * star ((Pi.single i 1 : QState 11) a))
    simp_rw [hHermitian, hDelta, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [basisSeed_parity_measured w m v a]
    change c * (answerSign (dotBits (v ∘ bankPrefix) m) * V o a) =
      answerSign (dotBits (v ∘ bankPrefix) m) * (c * V o a)
    ring
  · simp only [if_neg hClean, star_zero, mul_zero, Finset.sum_const_zero]

private theorem smallLarge_score_rule (w : Basis 9) (m : Qubits 9)
    (x : Qubits secondBodyWidth) (v : Qubits 11) :
    (smallLarge w m).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true ↔
      x parityProbe.control = dotBits (v ∘ bankPrefix) m := by
  let a := bodyReport x
  let b := bodyReport (basisOutcome v)
  have hA : a.length = 9 := List.length_ofFn
  have hB : b.length = 9 := List.length_ofFn
  have hBTake : b.take 9 = b := (List.take_eq_self_iff b).mpr hB.le
  have hARead : a.getD 0 false = x parityProbe.control := by
    change (List.ofFn (x ∘ secondLayout.report)).getD 0 false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rfl
  have hBRead : (fun i : Fin 9 => b.getD i.val false) = v ∘ bankPrefix := by
    funext i
    change (bodyReport (basisOutcome v)).getD i.val false = _
    rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
    rfl
  change (smallLarge w m).accepts (a.take 1) (b.take 9) = true ↔ _
  rw [hBTake]
  have hLength : (a.take 1).length = 1 := by rw [List.length_take, hA]; rfl
  change ((decide ((a.take 1).length = 1 ∧ b.length = 9)) &&
    ((a.take 1).getD 0 false == dotBits (fun i => b.getD i.val false) m)) = true ↔ _
  rw [hLength, hB]
  change ((a.take 1).getD 0 false == dotBits (fun i => b.getD i.val false) m) = true ↔ _
  rw [reportPrefix_getD _ _ _ (by decide : 0 < 1), hARead, hBRead, beq_iff_eq]

private theorem parity_probe_reject_zero (w : Basis 9) (m : Qubits 9) (c : ℂ)
    (x : Qubits secondBodyWidth) (v : Qubits 11)
    (h : (smallLarge w m).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false) :
    let U := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel w m)))
    let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)
    eprOutput c U V (basisOutcome v) x = 0 := by
  dsimp only
  rw [wordMeasurement_eprOutput basisBodyFit parityProbe (by decide) (by decide)]
  cases hs : x parityProbe.scratch
  · simp only [Bool.false_eq_true, if_false, basisParity_overlap_measured w m c]
    have he : x parityProbe.control ≠ dotBits (v ∘ bankPrefix) m := by
      intro he
      have ht := (smallLarge_score_rule w m x v).mpr he
      rw [h] at ht
      exact Bool.noConfusion ht
    let u := x parityProbe.control
    let v₀ := dotBits (v ∘ bankPrefix) m
    have hSign (p q : Bool) (hne : p ≠ q) : answerSign p * answerSign q = -1 := by
      cases p <;> cases q <;> simp_all [answerSign]
    let e := eprOutput c (nativeSeedMatrix basisBodyFit [])
      (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout w)) (basisOutcome v)
      (Function.update x parityProbe.control false)
    change (e + answerSign u * (answerSign v₀ * e)) / 2 = _
    rw [← mul_assoc, hSign u v₀ he]
    ring
  · rfl

/-- The exact native parity probe always agrees with the parity computed by
the verifier from the second full basis report. -/
theorem idealSmallLarge_perfect (w : Basis 9) (m : Qubits 9) (h : (smallLarge w m).WithinFrame) :
    idealSourceTrialScore (smallLarge w m) h = 1 := by
  let A := wordMeasurement parityProbe (observableWord (parityLabel w m))
  let B := basisCircuit fixedBasisLayout w
  let U := nativeSeedMatrix basisBodyFit A
  let V := nativeSeedMatrix basisBodyFit B
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have ha : questionCircuit secondLayout (smallLarge w m).first (secondQuestion_fits _ h.1).1 = A :=
    probe_for_parity w m _
  unfold idealSourceTrialScore
  rw [ha, ← nativePair_mass A B]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if (smallLarge w m).acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : (smallLarge w m).acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 := by
      by_cases hy : y ∈ Set.range basisOutcome
      · obtain ⟨v, rfl⟩ := hy
        exact parity_probe_reject_zero w m c x v (Bool.eq_false_of_not_eq_true hAccept)
      · rw [eprOutput_apply]
        have he (i : Qubits 11) : V y i = 0 := basisSeed_outside w y i hy
        simp only [he, zero_mul, Finset.sum_const_zero, mul_zero]
    simp [hz]

end

end QSampVerif.HNTest.NativeMeasurement
