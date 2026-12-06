import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralReference
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCross

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem normalizedHigh_sum {X Raw O : Type*} [Fintype X] [Fintype Raw]
    (weight : ℝ) (event : X × Raw → Bool) (row : X × Raw → O → ℂ) :
    (∑ i : X × Raw, if event i then (((Fintype.card X : ℝ)⁻¹ * weight : ℝ) : ℂ) • row i else 0) =
      (Fintype.card X : ℂ)⁻¹ • ∑ x : X, ∑ f : Raw, if event (x,f) then (weight : ℂ) • row (x,f) else 0 := by
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  cases event (x,f) <;> simp only [Bool.false_eq_true,if_false,if_true,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,smul_zero,smul_smul]

/-- The high exception of the original ranked paired output is
bounded by the geometric mean of the two literal original first-high
reference charges, after averaging over the full original roster. -/
theorem originalRankedGraphPairedHigh_centered {A O Ref Raw : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref] [Fintype Raw]
    {front prior V : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    (plans : Roster lam C × Raw → List MBQCCopyPlan) (cap start : ℕ)
    (record : ∀ i, MBQCOriginalRankedGraphRecord P (plans i) Ref cap start)
    (hCols : ∀ i (j : Fin (plans i).length), 0 < (plans i)[j].shape.columns)
    (u v : ∀ i, MBQCOriginalRosterCoherentSide P.n (plans i) Ref 0)
    (l b : ∀ i, MBQCOriginalCopyChoices (fun _ => Bool) 0 (record i).count)
    (selected : ∀ i, A ↪ Rows (plans i)) (aux : Roster lam C × Raw → Matrix Ref Ref ℂ)
    (observe : Roster lam C × Raw → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : ∀ i, ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe i))
    (high : Jobs lam C → Roster lam C → Raw → Bool) (weight ml mr : ℝ)
    (hWeight : 0 ≤ weight) (hL : 0 ≤ ml) (hR : 0 ≤ mr) (cutoff : ℕ)
    (ideal : O → ℝ) (hIdeal : ∀ o, 0 ≤ ideal o) (hIdealSum : ∑ o, ideal o = 1) :
    let left i := ((record i).withFrameTape (l i)).selectedPositiveOutput (hCols i) (u i) (selected i) (aux i) (observe i)
    let right i := ((record i).withFrameTape (b i)).selectedPositiveOutput (hCols i) (v i) (selected i) (aux i) (observe i)
    let cross i := (record i).selectedPairedOutput (hCols i) (u i) (v i) (l i) (b i) (selected i) (aux i) (observe i)
    let one (row : Roster lam C × Raw → O → ℂ) (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ f : Raw, ((Copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (Copies lam C j)), ((2 : ℂ)^(Copies lam C j))⁻¹ •
          ∑ c : Qubits (Copies lam C j),
            let x := (originalRankedJobFiber lam C j).symm (bg,k,c)
            if high j x f then (weight : ℂ) • row (x,f) else 0
    (∀ j bg, acceptedL1 (one left j bg) ≤ weight*((3/4 : ℝ)^(cutoff+1)*ml)) →
    (∀ j bg, acceptedL1 (one right j bg) ≤ weight*((3/4 : ℝ)^(cutoff+1)*mr)) →
    acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) ((Fintype.card (Roster lam C) : ℂ)⁻¹ •
      ∑ x : Roster lam C, ∑ f : Raw, if ∃ j, high j x f = true then (weight : ℂ) • cross (x,f) else 0)) ≤
      2*(((protocolPreparationJobs lam C).length : ℝ)*Real.exp (-(cutoff : ℝ)/16)*weight)*Real.sqrt (ml*mr) := by
  intro left right cross one hLeft hRight
  let Active (i : Roster lam C × Raw) := ∃ j, high j i.1 i.2 = true
  let event (i : Roster lam C × Raw) := decide (Active i)
  let Z (row : Roster lam C × Raw → O → ℂ) := (Fintype.card (Roster lam C) : ℂ)⁻¹ •
    ∑ x : Roster lam C, ∑ f : Raw, if ∃ j, high j x f = true then (weight : ℂ) • row (x,f) else 0
  let w := (Fintype.card (Roster lam C) : ℝ)⁻¹ * weight
  have hw : 0 ≤ w := by unfold w; positivity
  have hFold (row : Roster lam C × Raw → O → ℂ) :
      (∑ i, if event i then (w : ℂ) • row i else 0) = Z row := by
    rw [show w = (Fintype.card (Roster lam C) : ℝ)⁻¹ * weight from rfl,normalizedHigh_sum]
    unfold Z
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => ?_)
    by_cases h : ∃ j, high j x f = true
    · have hE : event (x,f) = true := decide_eq_true h
      rw [if_pos hE,if_pos h]
    · have hE : event (x,f) = false := decide_eq_false h
      simp only [hE,Bool.false_eq_true,if_false,if_neg h]
  have hPosL (i) (o) : left i o = ((left i o).re : ℂ) ∧ 0 ≤ (left i o).re :=
    ((record i).withFrameTape (l i)).selectedPositiveOutput_positive (hCols i) (u i) (selected i) (aux i) (observe i) (hObserve i) o
  have hPosR (i) (o) : right i o = ((right i o).re : ℂ) ∧ 0 ≤ (right i o).re :=
    ((record i).withFrameTape (b i)).selectedPositiveOutput_positive (hCols i) (v i) (selected i) (aux i) (observe i) (hObserve i) o
  let e := ((protocolPreparationJobs lam C).length : ℝ)*Real.exp (-(cutoff : ℝ)/16)*weight
  have he : 0 ≤ e := by unfold e; positivity
  have hBoundL : acceptedL1 (Z left) ≤ e*ml := by
    have h := originalRankedGraphLiteralFirstHigh_le lam C (fun x f => left (x,f)) (fun x f => hPosL (x,f)) high
      weight ml hWeight hL cutoff hLeft
    exact h.trans (le_of_eq (by unfold e; ring))
  have hBoundR : acceptedL1 (Z right) ≤ e*mr := by
    have h := originalRankedGraphLiteralFirstHigh_le lam C (fun x f => right (x,f)) (fun x f => hPosR (x,f)) high
      weight mr hWeight hR cutoff hRight
    exact h.trans (le_of_eq (by unfold e; ring))
  have h := MBQCOriginalRankedGraphRecord.selectedPairedOutput_centeredException_le plans cap start record hCols u v l b
    selected aux observe hObserve (fun _ => w) (fun _ => hw) event ideal hIdeal hIdealSum
  dsimp only at h
  rw [hFold,hFold,hFold] at h
  change acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) (Z cross)) ≤ 2*e*Real.sqrt (ml*mr)
  refine h.trans ?_
  have hRightSqrt : Real.sqrt (e*ml) * Real.sqrt (e*mr) = e*Real.sqrt (ml*mr) := by
    rw [Real.sqrt_mul he,Real.sqrt_mul he,Real.sqrt_mul hL]
    calc
      _ = (Real.sqrt e)^2 * (Real.sqrt ml * Real.sqrt mr) := by ring
      _ = _ := by rw [Real.sq_sqrt he]
  calc
    _ ≤ 2 * (Real.sqrt (e*ml) * Real.sqrt (e*mr)) := by gcongr
    _ = _ := by rw [hRightSqrt]; ring

end

end QSampVerif.HNTest.NativeMeasurement
