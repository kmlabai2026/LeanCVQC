import Theorems.Lem_QSampVerif_NativeSourceStoppedMarkedMass
import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler
import Theorems.Lem_QSampVerif_WeightedSourceMoment

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open FiniteDyadicRounding
open scoped Classical

/-- In the normalized independent mark experiment, fixing the mark set
and its chosen families leaves every unmarked family draw unrestricted.
The marginal therefore has the exact coefficient of the stopped sum. -/
theorem nativeStoppedMarkedTape_mass {K d : ℕ} (A : Finset (Fin K)) (hA : A.card = d)
    (family : ↥A → SourceDefectFamily) (r : ℝ) :
    (∑ tape : Fin K → Option SourceDefectFamily,
      if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) =
      (r^d * (1-r)^(K-d) / (63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (family i)| := by
  let slot (i : Fin K) (f : Option SourceDefectFamily) : ℝ :=
    if h : i ∈ A then
      if f = some (family ⟨i,h⟩) then r * sourceDefectFamilyLaw f else 0
    else (1-r)*sourceDefectFamilyLaw f
  have hTape (tape : Fin K → Option SourceDefectFamily) :
      (if ∀ i : ↥A, tape i.val = some (family i) then
        ∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (tape i)
      else 0) = ∏ i : Fin K, slot i (tape i) := by
    by_cases h : ∀ i : ↥A, tape i.val = some (family i)
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp only [slot,dif_pos hi,h ⟨i,hi⟩,if_true,sourceMarkCoin,decide_eq_true_eq,if_pos hi]
      · simp only [slot,dif_neg hi,sourceMarkCoin,decide_eq_true_eq,if_neg hi]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i.val) (by simp only [slot,dif_pos i.property,if_neg hi])
  simp_rw [hTape]
  rw [← Fintype.prod_sum slot,← nativeStoppedMarkedWeight_eq A hA family r]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [slot,dif_pos hi,Finset.sum_ite_eq',Finset.mem_univ,if_true,sourceDefectFamilyLaw]
  · simp only [slot,dif_neg hi,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one]

/-- The integer family tickets used by the native marked program and
the rounded mark bit jointly cost at most 121 tickets of variation per
retained position, even after running an adaptive quantum readout. -/
theorem nativeSourceMarkedTicketRuntime_tv_le {O : Type*} [Fintype O] (K bits : ℕ) (r : ℝ)
    (hr : r ∈ Set.Icc 0 1)
    (experiment : (Fin K → Bool × Option SourceDefectFamily) → O → ℝ)
    (hExp : ∀ tape o, 0 ≤ experiment tape o) (hNorm : ∀ tape, ∑ o, experiment tape o = 1) :
    let m := 2^bits
    let p (x : Bool × Option SourceDefectFamily) := sourceMarkCoin r x.1 * sourceDefectFamilyLaw x.2
    let q (x : Bool × Option SourceDefectFamily) :=
      law m (sourceMarkCoin r) false x.1 * ((sourceDefectFamilyTicketCount m x.2 : ℝ) / m)
    finiteTvDist
      (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, p (x i)) experiment)
      (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, q (x i)) experiment) ≤
      ((K * 121 : ℕ) : ℝ) / m := by
  intro m p q
  let mark := sourceMarkCoin r
  let mark' := law m mark false
  let family := sourceDefectFamilyLaw
  let family' := law m family none
  have hm : 0 < m := by unfold m; positivity
  have hq : q = fun x => mark' x.1 * family' x.2 := by
    funext x
    simp only [q,mark',family',law,sourceDefectFamilyTicketCount_eq]
    rfl
  rw [hq]
  let rounded (x : Bool × Option SourceDefectFamily) := mark' x.1 * family' x.2
  have hMark := sourceMarkCoin_nonneg r hr.1 hr.2
  have hMark' := law_nonneg m mark false
  have hMarkSum := sourceMarkCoin_sum r
  have hMarkSum' := law_sum m hm mark false hMark hMarkSum
  have hFamily := sourceDefectFamilyLaw_nonneg
  have hFamily' := law_nonneg m family none
  have hFamilySum := sourceDefectFamilyLaw_sum
  have hFamilySum' := law_sum m hm family none hFamily hFamilySum
  have hp : ∀ x, 0 ≤ p x := fun x => mul_nonneg (hMark x.1) (hFamily x.2)
  have hRounded : ∀ x, 0 ≤ rounded x := fun x => mul_nonneg (hMark' x.1) (hFamily' x.2)
  have hpSum : ∑ x, p x = 1 := by
    simp only [Fintype.sum_prod_type,p,← Finset.mul_sum,hFamilySum,mul_one,hMarkSum]
  have hRoundedSum : ∑ x, rounded x = 1 := by
    change ∑ x, mark' x = 1 at hMarkSum'
    change ∑ x, family' x = 1 at hFamilySum'
    simp only [Fintype.sum_prod_type,rounded,← Finset.mul_sum,hFamilySum',mul_one,hMarkSum']
  have hSlot : finiteTvDist p rounded ≤ (121 : ℝ)/m := by
    have hMarkTV := finiteTvDist_law_le m hm mark false hMark hMarkSum
    have hFamilyTV := finiteTvDist_law_le m hm family none hFamily hFamilySum
    have hMarkCard : ((Finset.univ : Finset Bool).erase false).card = 1 := by decide
    have hFamilyCard : ((Finset.univ : Finset (Option SourceDefectFamily)).erase none).card = 120 := by simp
    rw [hMarkCard] at hMarkTV
    rw [hFamilyCard] at hFamilyTV
    refine (finiteTvDist_product_le mark mark' family family' hMark' hFamily hMarkSum' hFamilySum).trans ?_
    exact (add_le_add hMarkTV hFamilyTV).trans_eq (by push_cast; ring)
  change finiteTvDist
    (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, p (x i)) experiment)
    (applyFiniteKernel (fun x : Fin K → Bool × Option SourceDefectFamily => ∏ i, rounded (x i)) experiment) ≤ _
  refine (finiteTvDist_applyFiniteKernel_le _ _ _ hExp hNorm).trans
    ((finiteTvDist_iid_le p rounded hp hRounded hpSum hRoundedSum K).trans ?_)
  rw [Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hSlot (Nat.cast_nonneg _)

/-- The same physical ticket comparison applies to the exponentially
weighted terminal readout. A tape with rejection may contribute zero
without completing any rejected quantum branch. -/
theorem nativeSourceMarkedTicketPayoff_le (K bits : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (B : ℝ) (payoff : (Fin K → Bool × Option SourceDefectFamily) → ℝ)
    (hPayoff : ∀ x, payoff x ∈ Set.Icc 0 B) :
    let m := 2^bits
    let p (x : Bool × Option SourceDefectFamily) := sourceMarkCoin r x.1 * sourceDefectFamilyLaw x.2
    let q (x : Bool × Option SourceDefectFamily) :=
      law m (sourceMarkCoin r) false x.1 * ((sourceDefectFamilyTicketCount m x.2 : ℝ) / m)
    |(∑ x : Fin K → Bool × Option SourceDefectFamily, (∏ i, p (x i)) * payoff x) -
      (∑ x : Fin K → Bool × Option SourceDefectFamily, (∏ i, q (x i)) * payoff x)| ≤
      B * (((K * 121 : ℕ) : ℝ) / m) := by
  intro m p q
  let Tape := Fin K → Bool × Option SourceDefectFamily
  let exactMass (tape : Tape) := ∏ i, p (tape i)
  let physicalMass (tape : Tape) := ∏ i, q (tape i)
  let keep (x y : Tape) : ℝ := if x = y then 1 else 0
  have hKeep (x : Tape) : ∑ y, keep x y = 1 := by
    simp only [keep,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hNonnegative (x y : Tape) : 0 ≤ keep x y := ite_nonneg zero_le_one le_rfl
  have hKernel (mass : Tape → ℝ) : applyFiniteKernel mass keep = mass := by
    funext y
    simp only [applyFiniteKernel,keep,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hTV := nativeSourceMarkedTicketRuntime_tv_le K bits r hr keep hNonnegative hKeep
  change finiteTvDist (applyFiniteKernel exactMass keep) (applyFiniteKernel physicalMass keep) ≤ _ at hTV
  rw [hKernel,hKernel] at hTV
  have hp : ∑ a, p a = 1 := by
    simp only [p,Fintype.sum_prod_type,← Finset.mul_sum,sourceDefectFamilyLaw_sum,mul_one,sourceMarkCoin_sum]
  have hQMark := law_sum m (by unfold m; positivity) (sourceMarkCoin r) false
    (sourceMarkCoin_nonneg r hr.1 hr.2) (sourceMarkCoin_sum r)
  have hQFamily : ∑ f, (sourceDefectFamilyTicketCount m f : ℝ) / m = 1 := by
    simp_rw [sourceDefectFamilyTicketCount_eq]
    exact law_sum m (by unfold m; positivity) sourceDefectFamilyLaw none sourceDefectFamilyLaw_nonneg sourceDefectFamilyLaw_sum
  have hq : ∑ a, q a = 1 := by
    simp only [q,Fintype.sum_prod_type,← Finset.mul_sum,hQFamily,mul_one,hQMark]
  have hExactMass : ∑ x, exactMass x = 1 := by unfold exactMass; rw [← Fintype.prod_sum]; simp [hp]
  have hPhysicalMass : ∑ x, physicalMass x = 1 := by unfold physicalMass; rw [← Fintype.prod_sum]; simp [hq]
  have hB := (hPayoff (fun _ => (false,none))).1.trans (hPayoff (fun _ => (false,none))).2
  exact (finitePayoff_tv_le exactMass physicalMass payoff B hExactMass hPhysicalMass hPayoff).trans
    (mul_le_mul_of_nonneg_left hTV hB)

end QSampVerif.HNTest.NativeLabel
