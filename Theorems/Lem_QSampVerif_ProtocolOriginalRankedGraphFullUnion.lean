import Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobFiber
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphExceptionUnion

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationCoinSlots originalRankedJobFiber

private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private theorem acceptedL1_normalizedSum_le {I O : Type*} [Fintype I] [Fintype O]
    (Y : I → O → ℂ) (bound : I → ℝ) (h : ∀ i, acceptedL1 (Y i) ≤ bound i) :
    acceptedL1 ((Fintype.card I : ℂ)⁻¹ • ∑ i, Y i) ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, bound i := by
  let c := (Fintype.card I : ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  rw [show (Fintype.card I : ℂ)⁻¹ = (c : ℂ) by simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
  simp only [acceptedL1,Pi.smul_apply,Finset.sum_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  calc
    _ ≤ ∑ o, ∑ i, ‖Y i o‖ := Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => h i

private theorem rosterRawTerms_product {X R O : Type*} [Fintype X] [Fintype R]
    (c : ℝ) (mass : R → ℝ) (row : X → R → O → ℂ) (take : X → R → Prop) [∀ x r, Decidable (take x r)] :
    (∑ i : X × R, if take i.1 i.2 then ((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2 else 0) =
      (c : ℂ) • ∑ x : X, ∑ r : R, if take x r then (mass r : ℂ) • row x r else 0 := by
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : take x r
  · simp only [if_pos h,Complex.ofReal_mul,smul_smul]
  · simp only [if_neg h,smul_zero]

private theorem rankRaw_comm {K C R Y : Type*} [Fintype K] [Fintype C] [Fintype R]
    [AddCommMonoid Y] [Module ℂ Y] (a b : ℂ) (f : R → K → C → Y) :
    (a • ∑ k, b • ∑ c, ∑ r, f r k c) = ∑ r, a • ∑ k, b • ∑ c, f r k c := by
  simp only [Finset.smul_sum]
  calc
    _ = ∑ k, ∑ r, ∑ c, a • b • f r k c :=
      Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Sum the high graph exception of every original preparation job
under the full decoded rank and color law. The hypothesis is the
literal raw-path bound with just the one job's independent ranks
and colors averaged, while all other original private fields stay fixed. -/
theorem originalAcceptedGraphHigh_fullRoster_le {R O : Type*} [Fintype R] [Fintype O]
    (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → R → O → ℂ) (mass : R → ℝ) (hMass : ∀ r, 0 ≤ mass r)
    (hRow : ∀ x r o, row x r o = ((row x r o).re : ℂ) ∧ 0 ≤ (row x r o).re)
    (high : Jobs lam C → Roster lam C → R → Bool)
    (bound : (j : Jobs lam C) → OriginalRankedJobBackground lam C j → ℝ) :
    let term (j : Jobs lam C) (x : Roster lam C) (r : R) :=
      if high j x r then (mass r : ℂ) • row x r else 0
    let one (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ r : R, ((copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (copies lam C j)), ((2 : ℂ)^(copies lam C j))⁻¹ •
          ∑ c : Qubits (copies lam C j), term j ((originalRankedJobFiber lam C j).symm (bg,k,c)) r
    (∀ j bg, acceptedL1 (one j bg) ≤ bound j bg) →
    let exceptional := (Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ x : Roster lam C, ∑ r : R,
      if ∃ j, high j x r = true then (mass r : ℂ) • row x r else 0
    acceptedL1 exceptional ≤ ∑ j : Jobs lam C,
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg := by
  intro term one hBound exceptional
  let c := (Fintype.card (Roster lam C) : ℝ)⁻¹
  let sample := Roster lam C × R
  let weight (i : sample) := c * mass i.2
  let output (i : sample) := row i.1 i.2
  let event (j : Jobs lam C) (i : sample) := high j i.1 i.2
  let budget (j : Jobs lam C) :=
    (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg
  have hWeight (i : sample) : 0 ≤ weight i := mul_nonneg (by unfold c; positivity) (hMass i.2)
  have hJob (j : Jobs lam C) :
      acceptedL1 (∑ i : sample, if event j i then (weight i : ℂ) • output i else 0) ≤ budget j := by
    have hProd := rosterRawTerms_product c mass row (fun x r => high j x r = true)
    change acceptedL1 (∑ i : sample, if high j i.1 i.2 then ((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2 else 0) ≤ _
    rw [hProd,show (c : ℂ) = (Fintype.card (Roster lam C) : ℂ)⁻¹ by simp only [c,Complex.ofReal_inv,Complex.ofReal_natCast]]
    change acceptedL1 ((Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ x : Roster lam C, ∑ r : R, term j x r) ≤ _
    have hAverage := originalRankedJobFiber_average lam C j (fun x => ∑ r : R, term j x r)
    have hOne (bg : OriginalRankedJobBackground lam C j) :
        ((copies lam C j).factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin (copies lam C j)),
          ((2 : ℂ)^(copies lam C j))⁻¹ • ∑ c : Qubits (copies lam C j), ∑ r : R,
            term j ((originalRankedJobFiber lam C j).symm (bg,k,c)) r = one j bg :=
      rankRaw_comm _ _ _
    simp only [hOne] at hAverage
    exact (congrArg acceptedL1 hAverage).le.trans (acceptedL1_normalizedSum_le (one j) (bound j) (hBound j))
  have h := originalAcceptedGraphHigh_union_le output weight hWeight (fun i => hRow i.1 i.2) event budget hJob
  let take (x : Roster lam C) (r : R) : Prop := ∃ j, high j x r = true
  let choose (x : Roster lam C) (r : R) : Decidable (take x r) := by
    unfold take
    exact Fintype.decidableExistsFintype
  change acceptedL1 (∑ i : sample, @ite (O → ℂ) (take i.1 i.2) (choose i.1 i.2)
    (((c*mass i.2 : ℝ) : ℂ) • row i.1 i.2) 0) ≤ _ at h
  rw [@rosterRawTerms_product _ _ _ _ _ c mass row take choose] at h
  have hSelect : (∑ x : Roster lam C, ∑ r : R,
      @ite (O → ℂ) (take x r) (choose x r) ((mass r : ℂ) • row x r) 0) =
      ∑ x : Roster lam C, ∑ r : R, @ite (O → ℂ) (∃ j, high j x r = true)
        (Nat.decidableExistsFin (fun j => high j x r = true)) ((mass r : ℂ) • row x r) 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases ht : ∃ j, high j x r = true
    · have ht' : take x r := ht
      simp only [if_pos ht,if_pos ht']
    · have ht' : ¬ take x r := ht
      simp only [if_neg ht,if_neg ht']
  have hTransport := (congrArg (fun sum : O → ℂ => acceptedL1 ((c : ℂ) • sum)) hSelect).symm.le.trans h
  simpa only [exceptional,c,Complex.ofReal_inv,Complex.ofReal_natCast] using hTransport

/-- The exact ranked preparation bound at the original strict cutoff
is within the exponential factor used in the final resource error. -/
theorem originalRankedGraphHigh_exponential (cutoff : ℕ) :
    (3/4 : ℝ)^(cutoff+1) ≤ Real.exp (-(cutoff : ℝ)/16) := by
  have hBase : (3/4 : ℝ) ≤ Real.exp (-(1/4)) := by
    linarith [Real.add_one_le_exp (-(1/4 : ℝ))]
  calc
    _ ≤ ((3/4 : ℝ)^cutoff)*1 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (3/4 : ℝ)^cutoff := mul_one _
    _ ≤ Real.exp (-(1/4))^cutoff := pow_le_pow_left₀ (by norm_num) hBase _
    _ = Real.exp (-(1/4)*(cutoff : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) cutoff])

end

end QSampVerif.HNTest.NativeMeasurement
