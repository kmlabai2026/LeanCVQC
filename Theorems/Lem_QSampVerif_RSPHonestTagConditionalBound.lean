import Theorems.Lem_QSampVerif_RSPHonestSelectedTagMass

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid HonestSourceEval
open scoped Classical Matrix

noncomputable section

private theorem sum_split_outside {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X]
    (e : J ↪ I) (f : (I → X) → ℝ) :
    (∑ a : I → X, f a) =
      ∑ o : Outside e → X, ∑ a : J → X, f ((splitAlong e).symm (a, o)) := by
  let E : (I → X) ≃ (J → X) × (Outside e → X) := splitAlong e
  exact (E.symm.sum_comp f).symm.trans (by rw [Fintype.sum_prod_type, Finset.sum_comm])

private theorem prod_split_outside {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : J ↪ I) (f : I → ℝ) :
    (∏ i, f i) = (∏ o : Outside e, f o.val) * ∏ j : J, f (e j) := by
  let _ : Fintype (Set.range e) := Subtype.fintype (· ∈ Set.range e)
  let range := Equiv.ofInjective e e.injective
  have h : (∏ j : J, f (e j)) = ∏ i : Set.range e, f i.val := range.prod_comp (fun i => f i.val)
  rw [h, mul_comm]
  exact (Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) f).symm

variable {r : ℕ} [NeZero r] (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

def HonestRSPSchedule.counterDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a
  if rspAttemptChecks C₀ depth modes.length log then
    ∏ i, bornWeight (d.attemptDrawState C₀ depth modes setup a i) else 0

def HonestRSPSchedule.continuationDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  let log := d.attemptDrawLog C₀ depth modes (sourceFirstDecoder sourceCircuit.code) setup a
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let states := d.attemptDrawState C₀ depth modes setup a
  if rspAttemptChecks C₀ depth modes.length log then
    (∏ i : Outside keep, bornWeight (states i.val)) * ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (effect log) (d.retainedProduct keep states s)).re else 0

def HonestRSPSchedule.tagDrawMass (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (a : Fin d.attempts → d.AttemptDraw S κ L) : ℝ :=
  d.continuationDrawMass C₀ depth modes setup hKeep (rspRetainedTagEffect r) a

/-- Condition on setup and the unretained branch. The actual counter event
is independent of the selected preparation data, so the continuation bound
multiplies the source-prefix pass probability. -/
theorem HonestRSPSchedule.continuationDrawMass_sum_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (effect : RSPAttemptLog → Matrix (Qubits (r * r * 9)) (Qubits (r * r * 9)) ℂ)
    (γ : ℝ)
    (hPass : ∀ o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L,
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect) :
    γ * (∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a) ≤
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.continuationDrawMass C₀ depth modes setup hKeep effect a := by
  let decode := sourceFirstDecoder sourceCircuit.code
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let D := d.AttemptDraw S κ L
  let X := ((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))
  let Counter := d.counterDrawMass (S := S) (κ := κ) (L := L) C₀ depth modes setup
  let Test := d.continuationDrawMass (S := S) (κ := κ) (L := L) C₀ depth modes setup hKeep effect
  change γ * (∑ a, Counter a) ≤ ∑ a, Test a
  rw [sum_split_outside keep Counter, sum_split_outside keep Test, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  let draw (a : RSPTagVertex r → D) := (splitAlong keep).symm (a, o)
  let dummy : RSPTagVertex r → D := fun _ => ((fun _ => false, fun _ => false), (fun _ => false, fun _ => false))
  let stats (a : RSPTagVertex r → D) := d.attemptDrawLog C₀ depth modes decode setup (draw a)
  let ψ (a : RSPTagVertex r → D) := d.attemptDrawState C₀ depth modes setup (draw a)
  let W := ∏ i : Outside keep, bornWeight (ψ dummy i.val)
  have hNonneg : 0 ≤ W := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDraw (a : RSPTagVertex r → D) (i : Outside keep) : draw a i.val = draw dummy i.val :=
    (splitAlong_unselected keep (a, o) i).trans (splitAlong_unselected keep (dummy, o) i).symm
  have hSelected (a : RSPTagVertex r → D) (v : RSPTagVertex r) : draw a (keep v) = a v :=
    splitAlong_selected keep _ v
  have hStats (a : RSPTagVertex r → D) :
      rspAttemptChecks C₀ depth modes.length (stats a) = rspAttemptChecks C₀ depth modes.length (stats dummy) := by
    apply d.attemptDrawChecks_congr C₀ depth modes decode setup (draw a) (draw dummy) _ hCal
    intro i hi
    have hn : i ∉ Set.range keep := by
      rintro ⟨v, rfl⟩
      rw [d.setupKept_isPrep C₀ depth modes.length setup hKeep v] at hi
      contradiction
    exact hDraw a ⟨i, hn⟩
  have hOutside (a : RSPTagVertex r → D) : (∏ i : Outside keep, bornWeight (ψ a i.val)) = W := by
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg bornWeight (d.attemptDrawState_eq C₀ depth modes setup (draw a) (draw dummy) i.val (hDraw a i))
  let wgt (v : RSPTagVertex r) (a : D) := bornWeight (d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) a)
  have hLocal (a : RSPTagVertex r → D) (v : RSPTagVertex r) :
      bornWeight (ψ a (keep v)) = wgt v (a v) := by
    change bornWeight (d.attemptDrawState C₀ depth modes setup (draw a) (keep v)) = _
    rw [hPrep (draw a) v, hSelected]
  let observe (a : RSPTagVertex r → D) :=
    ∑ s : RSPTagVertex r → d.AttemptSpectator,
      (quad (effect (stats a)) (d.retainedProduct keep (ψ a) s)).re
  have hC (a : RSPTagVertex r → D) : Counter (draw a) =
      if rspAttemptChecks C₀ depth modes.length (stats dummy) then W * ∏ v, wgt v (a v) else 0 := by
    unfold Counter HonestRSPSchedule.counterDrawMass
    change (if rspAttemptChecks C₀ depth modes.length (stats a) then ∏ i, bornWeight (ψ a i) else 0) = _
    rw [hStats, prod_split_outside keep, hOutside a]
    simp only [hLocal]
  have hT (a : RSPTagVertex r → D) : Test (draw a) =
      if rspAttemptChecks C₀ depth modes.length (stats dummy) then W * observe a else 0 := by
    unfold Test HonestRSPSchedule.continuationDrawMass
    change (if rspAttemptChecks C₀ depth modes.length (stats a) then
      (∏ i : Outside keep, bornWeight (ψ a i.val)) * observe a else 0) = _
    rw [hStats, hOutside]
  change γ * (∑ a, Counter (draw a)) ≤ ∑ a, Test (draw a)
  simp only [hC, hT]
  cases h : rspAttemptChecks C₀ depth modes.length (stats dummy)
  · simp
  · simp only [if_true, ← Finset.mul_sum]
    have hProd : (∑ a : RSPTagVertex r → D, ∏ v, wgt v (a v)) = X ^ (r * r) := by
      refine (Fintype.prod_sum wgt).symm.trans ?_
      trans ∏ _ : RSPTagVertex r, X
      · apply Finset.prod_congr rfl
        intro v _
        exact d.preparationDrawState_sum (d.setupKeptAxes C₀ depth modes setup hKeep v)
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_congr (rspTagVertexOrder r), Fintype.card_fin]
    have hSum : (∑ a : RSPTagVertex r → D, observe a) = d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
      unfold observe HonestRSPSchedule.selectedContinuationSum
      rw [Fintype.sum_prod_type]
    rw [hProd, hSum, ← mul_assoc, mul_comm γ W, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPass o) hNonneg

theorem HonestRSPSchedule.tagDrawMass_sum_lower (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth)
    (hPrep : ∀ (a : Fin d.attempts → d.AttemptDraw S κ L) (v : RSPTagVertex r),
      let i := d.setupKept C₀ depth modes.length setup hKeep v
      d.attemptDrawState C₀ depth modes setup a i = d.preparationDrawState (d.setupKeptAxes C₀ depth modes setup hKeep v) (a i))
    (γ : ℝ)
    (hPass : ∀ o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L,
      γ * (((2 : ℝ) ^ S.genCoins κ L) * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))) ^ (r * r) ≤
        d.selectedTagSum C₀ depth modes setup hKeep o) :
    γ * (∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.counterDrawMass C₀ depth modes setup a) ≤
      ∑ a : Fin d.attempts → d.AttemptDraw S κ L, d.tagDrawMass C₀ depth modes setup hKeep a :=
  d.continuationDrawMass_sum_lower C₀ depth modes setup hKeep hCal hPrep (rspRetainedTagEffect r) γ hPass

end

end QSampVerif.HNTest.NativeMeasurement
