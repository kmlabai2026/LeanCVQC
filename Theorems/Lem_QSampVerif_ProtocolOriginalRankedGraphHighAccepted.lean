import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHighSum
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPositiveContinuation

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem acceptedL1_sum_le {I O : Type*} [Fintype I] [Fintype O] (val : I → O → ℂ) :
    acceptedL1 (∑ i, val i) ≤ ∑ i, acceptedL1 (val i) := by
  simp only [acceptedL1,Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun o _ => norm_sum_le _ _

private theorem acceptedL1_scale {O : Type*} [Fintype O] (x : O → ℂ) (c : ℝ) (hc : 0 ≤ c) :
    acceptedL1 ((c : ℂ) • x) = c * acceptedL1 x := by
  simp only [acceptedL1,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,Finset.mul_sum]

private theorem rankedRead_sum_bound {I J R C O : Type*}
    [Fintype I] [Fintype J] [Fintype R] [Fintype C] [Fintype O]
    (high : I → Prop) [DecidablePred high] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Y : I → J → R → C → O → ℂ) (trace : I → J → R → C → ℝ)
    (h : ∀ i j r c, acceptedL1 (Y i j r c) ≤ trace i j r c) :
    acceptedL1 (∑ i, ∑ j, if high i then (a : ℂ) • (∑ r, (b : ℂ) • ∑ c, Y i j r c) else 0) ≤
      ∑ i, ∑ j, if high i then a * (∑ r, b * ∑ c, trace i j r c) else 0 := by
  refine (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases hHigh : high i
  · rw [if_pos hHigh,if_pos hHigh,acceptedL1_scale _ a ha]
    apply mul_le_mul_of_nonneg_left _ ha
    refine (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [acceptedL1_scale _ b hb]
    exact mul_le_mul_of_nonneg_left ((acceptedL1_sum_le _).trans (Finset.sum_le_sum fun c _ => h i j r c)) hb
  · simp only [if_neg hHigh,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,le_refl]

/-- The original high graph event on a positive Fourier arm remains
bounded after the actual guarded verifier continuation. Both the
ranked private average and every original raw reply are retained. -/
theorem originalRankedPreparationGraphHighAccepted_le {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)]
      (observe : record.Hist → record.Tail → Equiv.Perm (Fin m) → (Fin m → Bool) →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)),
    (∀ f t r c, active r c → ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe f t r c)) →
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support (f : record.Hist) := originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli
    let output (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput
        (columns r c) (w r c) (selected r c) aux (observe f t r c) else 0
    let exceptional := ∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
      (m.factorial : ℂ)⁻¹ • (∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c, output f t r c) else 0
    acceptedL1 exceptional ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ observe hObserve hCipher hCharge hClear hTouched
    support output exceptional
  let a := (m.factorial : ℝ)⁻¹
  let b := ((2 : ℝ)^m)⁻¹
  let trace (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
    if active r c then ((record.onHistory f t).transport (geom r c)).selectedTrace
      (columns r c) (w r c) (selected r c) aux else 0
  have hCell (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :
      acceptedL1 (output f t r c) ≤ trace f t r c := by
    by_cases h : active r c
    · unfold output trace
      rw [if_pos h,if_pos h]
      exact ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput_le (columns r c) (w r c)
        (selected r c) aux (observe f t r c) (hObserve f t r c h)
    · simp only [output,trace,if_neg h,acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero,le_refl]
  have hOutput : acceptedL1 exceptional ≤
      ∑ f : record.Hist, ∑ t : record.Tail, if threshold ≤ (support f).card then
        a * (∑ r, b * ∑ c, trace f t r c) else 0 := by
    have h := rankedRead_sum_bound (fun f : record.Hist => threshold ≤ (support f).card)
      (a := a) (b := b) (by unfold a; positivity) (by unfold b; positivity) output trace hCell
    simpa only [exceptional,a,b,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat]
      using h
  exact hOutput.trans (originalRankedPreparationGraphHighTrace_le P cap start kind v ell bits π before after order
    baseRank baseColors marks η hη aux threshold record u w selected columns active hCipher hCharge hClear hTouched)

end

end QSampVerif.HNTest.NativeMeasurement
