import Theorems.Lem_QSampVerif_HNBellOverlapSupport

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem both_native_mass (A B : Layered secondBodyWidth) :
    let U := nativeSeedMatrix basisBodyFit A
    let V := nativeSeedMatrix basisBodyFit B
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2 = 1 := by
  dsimp only
  rw [Finset.sum_comm, eprOutput_born, nativeSeedMatrix_isometry, nativeSeedMatrix_isometry, Matrix.one_mul,
    eprScale11_norm, Matrix.trace_one]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

private def bellBit (s : Bool) (x : Qubits secondBodyWidth) (r : Fin 4) (b : Bool) : Bool :=
  x (bellEdgeBank fixedBasisLayout s (r, b))

private def basisBit (s : Bool) (a : Qubits 11) (r : Fin 4) (b : Bool) : Bool :=
  a (edge s r b)

private theorem fullReport_length (x : Qubits secondBodyWidth) : (bodyReport x).length = 9 :=
  List.length_ofFn

private theorem bellReport_bit (s : Bool) (x : Qubits secondBodyWidth) (h : bellCopied s x)
    (r : Fin 4) (b : Bool) : (bodyReport x).getD (b.toNat * 4 + r.val) false = bellBit s x r b := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have hLen : b.toNat * 4 + r.val < 9 := by cases b <;> simp <;> omega
  let j : Fin 9 := ⟨b.toNat * 4 + r.val, hLen⟩
  have he := congrFun h j
  unfold bodyReport
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hLen]
  change x (fixedBasisLayout.report j) = _
  change x (fixedBasisLayout.report j) = _ at he
  rw [he]
  cases b
  · have hj : j.val < 4 := by simp [j]
    have hR : (⟨j.val, hj⟩ : Fin 4) = r := Fin.ext (by simp [j])
    rw [bellRoute, dif_pos hj, hR]
    rfl
  · have hj : ¬ j.val < 4 := by change ¬4 + r.val < 4; omega
    have hj' : j.val < 8 := by change 4 + r.val < 8; omega
    rw [bellRoute, dif_neg hj, dif_pos hj']
    have hR : (⟨j.val - 4, by omega⟩ : Fin 4) = r := Fin.ext (by simp [j])
    rw [hR]
    rfl

private theorem basisReport_bit (s : Bool) (v : Qubits 11) (r : Fin 4) (b : Bool) :
    (bodyReport (basisOutcome v)).getD ((if b then (pairWire s r).2 else (pairWire s r).1).val) false =
      basisBit s v r b := by
  let j : Fin 9 := if b then (pairWire s r).2 else (pairWire s r).1
  rw [basisOutcome_report, List.getD_eq_getElem?_getD]
  change ((List.ofFn (fun i : Fin 9 => v (Fin.castLEEmb (by decide : 9 ≤ 11) i)))[j.val]?).getD false = _
  rw [List.getElem?_ofFn, dif_pos j.isLt]
  rfl

private theorem bellReport_prefix_bit (s : Bool) (x : Qubits secondBodyWidth) (h : bellCopied s x)
    (r : Fin 4) (b : Bool) :
    ((bodyReport x).take 8).getD (b.toNat * 4 + r.val) false = bellBit s x r b := by
  have hLt : b.toNat * 4 + r.val < 8 := by cases b <;> simp <;> omega
  rw [reportPrefix_getD _ _ _ hLt, bellReport_bit s x h]

private theorem question_answer_bell (s : Bool) : (Question.bell s : Question 9).answerBits = 8 := by
  cases s <;> decide

private theorem bellCount_eq (s : Bool) : bellCount 9 s = 4 := by cases s <;> decide

private theorem bellBasis_accept_of_edges (s component : Bool) (x : Qubits secondBodyWidth) (v : Qubits 11)
    (hc : bellCopied s x) (h : ∀ r : Fin 4, xor (basisBit s v r false) (basisBit s v r true) =
      bellBit s x r component) :
    (HNTest.bellBasis 9 s component).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true := by
  let a := (bodyReport x).take 8
  let b := bodyReport (basisOutcome v)
  have hTake : b.take 9 = b := (List.take_eq_self_iff b).mpr (fullReport_length _).le
  have ha : a.length = 8 := by rw [List.length_take, fullReport_length]; rfl
  have hb : b.length = 9 := fullReport_length _
  unfold Trial.acceptsReport
  change (HNTest.bellBasis 9 s component).accepts ((bodyReport x).take (Question.bell s : Question 9).answerBits) (b.take 9) = true
  rw [question_answer_bell, hTake]
  unfold Trial.accepts
  change (decide (a.length = (Question.bell s : Question 9).answerBits ∧ b.length = 9) && _) = true
  rw [question_answer_bell, ha, hb]
  change decide (∀ j : Fin (bellCount 9 s), _) = true
  apply decide_eq_true
  intro j
  let r := Fin.cast (bellCount_eq s) j
  have h₀ : (pairWire s r).1 = (bellRows 9 s j).1 := rfl
  have h₁ : (pairWire s r).2 = (bellRows 9 s j).2 := rfl
  change xor (b.getD (bellRows 9 s j).1.val false) (b.getD (bellRows 9 s j).2.val false) =
    a.getD (component.toNat * bellCount 9 s + j.val) false
  rw [← h₀, ← h₁]
  have hR : j.val = r.val := rfl
  have hIdx : component.toNat * bellCount 9 s + j.val = component.toNat * 4 + r.val :=
    congrArg₂ (fun n i => component.toNat * n + i) (bellCount_eq s) hR
  rw [hIdx, bellReport_prefix_bit s x hc r component]
  exact (congrArg₂ xor (basisReport_bit s v r false) (basisReport_bit s v r true)).trans (h r)

private theorem sign_accept_of_edges (s mixed : Bool) (x : Qubits secondBodyWidth) (v : Qubits 11)
    (hc : bellCopied s x) (h : ∀ r : Fin 4, bellBit s x r true ≠ mixed →
      xor (basisBit s v r false) (basisBit s v r true) ≠ xor (bellBit s x r false) (bellBit s x r true)) :
    (signConsistency 9 s mixed).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = true := by
  let a := (bodyReport x).take 8
  let b := bodyReport (basisOutcome v)
  have hTake : b.take 9 = b := (List.take_eq_self_iff b).mpr (fullReport_length _).le
  have ha : a.length = 8 := by rw [List.length_take, fullReport_length]; rfl
  have hb : b.length = 9 := fullReport_length _
  unfold Trial.acceptsReport
  change (signConsistency 9 s mixed).accepts ((bodyReport x).take (Question.bell s : Question 9).answerBits) (b.take 9) = true
  rw [question_answer_bell, hTake]
  unfold Trial.accepts
  change (decide (a.length = (Question.bell s : Question 9).answerBits ∧ b.length = 9) && _) = true
  rw [question_answer_bell, ha, hb]
  change decide (∀ j : Fin (bellCount 9 s), _) = true
  apply decide_eq_true
  intro j
  let r := Fin.cast (bellCount_eq s) j
  have h₀ : (pairWire s r).1 = (bellRows 9 s j).1 := rfl
  have h₁ : (pairWire s r).2 = (bellRows 9 s j).2 := rfl
  change a.getD (true.toNat * bellCount 9 s + j.val) false ≠ mixed →
    xor (b.getD (bellRows 9 s j).1.val false) (b.getD (bellRows 9 s j).2.val false) ≠
      xor (a.getD (false.toNat * bellCount 9 s + j.val) false)
        (a.getD (true.toNat * bellCount 9 s + j.val) false)
  rw [← h₀, ← h₁]
  have hR : j.val = r.val := rfl
  have hIdx (flag : Bool) : flag.toNat * bellCount 9 s + j.val = flag.toNat * 4 + r.val :=
    congrArg₂ (fun n i => flag.toNat * n + i) (bellCount_eq s) hR
  rw [hIdx false, hIdx true, bellReport_prefix_bit s x hc r false, bellReport_prefix_bit s x hc r true]
  rw [show b.getD (pairWire s r).1.val false = _ from basisReport_bit s v r false,
    show b.getD (pairWire s r).2.val false = _ from basisReport_bit s v r true]
  exact h r

private theorem bell_trial_perfect (s : Bool) (b : Basis 9) (check : Str → Str → Bool)
    (h : (⟨.bell s, .basis b, check⟩ : Trial 9).WithinFrame)
    (hRule : ∀ x v, bellCopied s x →
      (⟨.bell s, .basis b, check⟩ : Trial 9).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false →
      ∃ r : Fin 4, bellPairOverlap (bellBit s x r false) (bellBit s x r true)
        (axes b (pairWire s r).1) (axes b (pairWire s r).2)
        (basisBit s v r false) (basisBit s v r true) = 0) :
    idealSourceTrialScore (⟨.bell s, .basis b, check⟩ : Trial 9) h = 1 := by
  let t : Trial 9 := ⟨.bell s, .basis b, check⟩
  let U := nativeSeedMatrix basisBodyFit (bellCircuit fixedBasisLayout s)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout b)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hz (x y : Qubits secondBodyWidth)
      (hFail : t.acceptsReport (bodyReport x) (bodyReport y) = false) :
      eprOutput c U V y x = 0 := by
    by_cases hy : y ∈ Set.range basisOutcome
    · obtain ⟨v, rfl⟩ := hy
      by_cases hc : bellCopied s x
      · obtain ⟨r, hr⟩ := hRule x v hc hFail
        exact bellBasis_overlap_zero s b x v r hr
      · rw [eprOutput_apply]
        have hh (i : Qubits 11) : U x i = 0 := bellSeed_uncopied s x i hc
        simp only [hh, star_zero, mul_zero, Finset.sum_const_zero]
    · rw [eprOutput_apply]
      have hh (i : Qubits 11) : V y i = 0 := basisSeed_outside b y i hy
      simp only [hh, zero_mul, Finset.sum_const_zero, mul_zero]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) = _
  rw [← both_native_mass (bellCircuit fixedBasisLayout s) (basisCircuit fixedBasisLayout b)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos h]
  · rw [if_neg h, hz x y (Bool.eq_false_of_not_eq_true h), norm_zero, zero_pow (by decide)]

theorem idealBellBasis_perfect (s component : Bool) (h : (HNTest.bellBasis 9 s component).WithinFrame) :
    idealSourceTrialScore (HNTest.bellBasis 9 s component) h = 1 := by
  apply bell_trial_perfect
  intro x v hc hFail
  have hn : ¬∀ r : Fin 4, xor (basisBit s v r false) (basisBit s v r true) = bellBit s x r component := by
    intro h
    change (HNTest.bellBasis 9 s component).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
    rw [bellBasis_accept_of_edges s component x v hc h] at hFail
    exact Bool.noConfusion hFail
  obtain ⟨r, hr⟩ := not_forall.mp hn
  refine ⟨r, ?_⟩
  cases component
  · exact bellPairOverlap_X_zero _ _ _ _ hr
  · exact bellPairOverlap_Z_zero _ _ _ _ hr

private theorem alternating_axes_pair (s : Bool) (r : Fin 4) :
    (alternatingGF 9 (pairWire s r).1, alternatingGF 9 (pairWire s r).2) =
      if s then (F, G) else (G, F) := by
  have h₀ : (pairWire s r).1.val % 2 = s.toNat := by
    change (s.toNat + 2 * r.val) % 2 = s.toNat
    cases s <;> simp
  have h₁ : (pairWire s r).2.val % 2 = (!s).toNat := by
    change (s.toNat + 2 * r.val + 1) % 2 = (!s).toNat
    cases s
    · change (0 + 2 * r.val + 1) % 2 = 1
      omega
    · change (1 + 2 * r.val + 1) % 2 = 0
      omega
  simp only [alternatingGF, h₀, h₁]
  cases s <;> rfl

theorem idealSignConsistency_perfect (s mixed : Bool) (h : (signConsistency 9 s mixed).WithinFrame) :
    idealSourceTrialScore (signConsistency 9 s mixed) h = 1 := by
  cases mixed
  · apply bell_trial_perfect
    intro x v hc hFail
    have hn : ¬∀ r : Fin 4, bellBit s x r true ≠ false →
        xor (basisBit s v r false) (basisBit s v r true) ≠ xor (bellBit s x r false) (bellBit s x r true) := by
      intro h
      change (signConsistency 9 s false).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
      rw [sign_accept_of_edges s false x v hc h] at hFail
      exact Bool.noConfusion hFail
    push Not at hn
    obtain ⟨r, hr, hp⟩ := hn
    refine ⟨r, ?_⟩
    have hz := Bool.eq_true_of_not_eq_false hr
    rw [hz] at hp ⊢
    exact bellPairOverlap_GG_zero _ _ _ hp
  · apply bell_trial_perfect
    intro x v hc hFail
    have hn : ¬∀ r : Fin 4, bellBit s x r true ≠ true →
        xor (basisBit s v r false) (basisBit s v r true) ≠ xor (bellBit s x r false) (bellBit s x r true) := by
      intro h
      change (signConsistency 9 s true).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false at hFail
      rw [sign_accept_of_edges s true x v hc h] at hFail
      exact Bool.noConfusion hFail
    push Not at hn
    obtain ⟨r, hr, hp⟩ := hn
    refine ⟨r, ?_⟩
    have hz := Bool.eq_false_of_not_eq_true hr
    rw [hz, Bool.xor_false] at hp
    rw [hz]
    have hAxes := alternating_axes_pair s r
    cases s
    · have h₀ := congrArg Prod.fst hAxes
      have h₁ := congrArg Prod.snd hAxes
      change alternatingGF 9 (pairWire false r).1 = G at h₀
      change alternatingGF 9 (pairWire false r).2 = F at h₁
      change bellPairOverlap _ false (alternatingGF 9 (pairWire false r).1) (alternatingGF 9 (pairWire false r).2) _ _ = 0
      rw [h₀, h₁]
      exact bellPairOverlap_GF_zero _ _ _ hp
    · have h₀ := congrArg Prod.fst hAxes
      have h₁ := congrArg Prod.snd hAxes
      change alternatingGF 9 (pairWire true r).1 = F at h₀
      change alternatingGF 9 (pairWire true r).2 = G at h₁
      change bellPairOverlap _ false (alternatingGF 9 (pairWire true r).1) (alternatingGF 9 (pairWire true r).2) _ _ = 0
      rw [h₀, h₁]
      exact bellPairOverlap_FG_zero _ _ _ hp

theorem sourceTrial_bell_ideal (c : SourceTestCoins) (h : c.item = 1) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have ht : sourceTrial c = HNTest.bellBasis 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun t => ∀ h : t.WithinFrame, idealSourceTrialScore t h = 1)
    (idealBellBasis_perfect c.pairing c.component) ht.symm (cliffordTrial_withinFrame c)

theorem sourceTrial_sign_ideal (c : SourceTestCoins) (h : c.item = 2) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 := by
  have ht : sourceTrial c = signConsistency 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun t => ∀ h : t.WithinFrame, idealSourceTrialScore t h = 1)
    (idealSignConsistency_perfect c.pairing c.component) ht.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement
