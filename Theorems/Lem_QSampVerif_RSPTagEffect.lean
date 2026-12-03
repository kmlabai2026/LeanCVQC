import Theorems.Lem_QSampVerif_RSPTagRound
import Theorems.Lem_QSampVerif_HNNativeEPROverlap
import Theorems.Lem_QSampVerif_IndependentEnsembleHybrid

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix ComplexOrder Classical

noncomputable section

/-- The exact effect on a native round's incoming state, with its fixed
classical message and the verifier's report predicate. -/
def nativeRoundEffect {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let U := reportRows (step.responseMatrix message) (fun x => accept (step.outW.map x))
  Uᴴ * U

theorem nativeRoundEffect_bounded {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool) :
    IndependentEnsembleHybrid.IsEffect (nativeRoundEffect step message accept) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let U := step.responseMatrix message
  let P := nativeRoundEffect step message accept
  let Q := nativeRoundEffect step message (fun raw => !accept raw)
  have hId : Uᴴ * U = 1 := by
    ext i j
    have h := congrFun (congrFun (step.responseMatrix_unitary message) i) j
    by_cases he : i = j
    · simpa only [Matrix.one_apply, he, if_true] using h
    · simpa only [Matrix.one_apply, he, if_false] using h
  have hSum : P + Q = 1 := by
    rw [← hId]
    ext i j
    simp only [P, Q, nativeRoundEffect, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      reportRows, Matrix.of_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : accept (step.outW.map x) = true
    · simp [h, U]
    · simp [Bool.eq_false_of_not_eq_true h, U]
  exact ⟨Matrix.posSemidef_conjTranspose_mul_self _, (eq_sub_of_add_eq' hSum) ▸
    Matrix.posSemidef_conjTranspose_mul_self _⟩

private theorem project_summed_reports {n : ℕ} (readout : List (Fin n)) (accept : Str → Bool) (ψ : QState n) :
    (∑ a : Qubits readout.length, if accept (List.ofFn a) then bornWeight (project readout a ψ) else 0) =
      ∑ x, if accept (readout.map x) then ‖ψ x‖ ^ 2 else 0 := by
  let observed (x : Qubits n) : Qubits readout.length := x ∘ readout.get
  have hProj (a : Qubits readout.length) (x : Qubits n) : project readout a ψ x =
      if observed x = a then ψ x else 0 := by
    unfold project
    apply if_congr _ rfl rfl
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hWord (x : Qubits n) : List.ofFn (observed x) = readout.map x := by
    unfold observed
    rw [← List.map_ofFn, show List.ofFn readout.get = readout from List.ofFn_getElem]
  have hExpand (a : Qubits readout.length) :
      (if accept (List.ofFn a) then bornWeight (project readout a ψ) else 0) =
        ∑ x, if observed x = a then (if accept (List.ofFn a) then ‖ψ x‖ ^ 2 else 0) else 0 := by
    simp only [bornWeight, hProj]
    by_cases h : accept (List.ofFn a) = true
    · simp only [h, if_true]
      apply Finset.sum_congr rfl
      intro x _
      split <;> simp
    · simp only [Bool.eq_false_of_not_eq_true h, Bool.false_eq_true, if_false, ite_self, Finset.sum_const_zero]
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (observed x)]
  · rw [if_pos rfl, hWord]
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

/-- The positive effect computes the physical probability of acceptance of the
literal projected report, including all raw reply lengths and ordering. -/
theorem nativeRoundEffect_evaluate {n : ℕ} (step : RoundStep n) (message : Str) (accept : Str → Bool)
    (ψ : QState n) :
    (quad (nativeRoundEffect step message accept) ψ).re =
      ∑ a : Qubits step.outW.length, if accept (List.ofFn a) then bornWeight
        (project step.outW a (runLayered step.circ (loadX step.inW (padEnc message) ψ))) else 0 := by
  let U := step.responseMatrix message
  let V := reportRows U (fun x => accept (step.outW.map x))
  let o := runLayered step.circ (loadX step.inW (padEnc message) ψ)
  let v := V *ᵥ ψ
  have hVec (x : Qubits n) : v x = if accept (step.outW.map x) then o x else 0 := by
    have he := congrFun (step.responseMatrix_mulVec message ψ) x
    change (U *ᵥ ψ) x = o x at he
    unfold v V
    by_cases h : accept (step.outW.map x) = true
    · simpa only [Matrix.mulVec, dotProduct, reportRows, Matrix.of_apply, h, if_true] using he
    · simp only [Matrix.mulVec, dotProduct, reportRows, Matrix.of_apply,
        Bool.eq_false_of_not_eq_true h, Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero]
  have hQuad : quad (nativeRoundEffect step message accept) ψ = star v ⬝ᵥ v := by
    change star ψ ⬝ᵥ ((Vᴴ * V) *ᵥ ψ) = star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ)
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  rw [hQuad, project_summed_reports]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hVec]
  split
  · rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]
  · simp

variable {r : ℕ} [NeZero r]

/-- The global tag effect on the abstract attempt data, using the same
chronological ports and accepted reply predicate as the physical round. -/
def rspStaticTagEffect {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  nativeRoundEffect (rspTagNativeStep r ports) [] (rspTagReplyAccepted r log)

theorem rspStaticTagEffect_bounded {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) :
    IndependentEnsembleHybrid.IsEffect (rspStaticTagEffect log hKeep hb hn bank) :=
  nativeRoundEffect_bounded _ _ _

private theorem empty_load {n : ℕ} (ψ : QState n) : loadX [] (padEnc []) ψ = ψ := by
  have hMask (j : Fin n) : xmask [] (padEnc []) j = false := rfl
  funext x
  change ψ (fun j => xor (x j) (xmask [] (padEnc []) j)) = ψ x
  apply congrArg ψ
  funext j
  rw [hMask, Bool.xor_false]

set_option maxHeartbeats 700000 in
/-- Every exact ideal retained product passes the joint tag effect with its
entire Born mass. Unused data and relative phases remain unrestricted. -/
theorem rspStaticTagEffect_honest {n : ℕ} (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n) (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x) :
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    (quad (rspStaticTagEffect log hKeep hb hn bank) input).re = bornWeight input := by
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let ports := rspTagIncidenceWire r bank (rspTagChosenAttempts r log hKeep hb hn)
  let step := rspTagNativeStep r ports
  let ζ := runLayered step.circ input
  change (quad (nativeRoundEffect step [] (rspTagReplyAccepted r log)) input).re = _
  rw [nativeRoundEffect_evaluate, project_summed_reports]
  have hLoad : loadX step.inW (padEnc []) input = input := empty_load input
  have hMass : bornWeight ζ = bornWeight input := runLayered_preserves_born_weight step.circ input
  rw [hLoad, ← hMass]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : ζ x = 0
  · change (if rspTagReplyAccepted r log (step.outW.map x) then ‖ζ x‖ ^ 2 else 0) = ‖ζ x‖ ^ 2
    simp [hx]
  · exact if_pos (chronologicalTagReport_accepted r log hKeep hb hn bank unused hUnused x hx)

end

end QSampVerif.HNTest.NativeMeasurement
