import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.SourceMarkNativeTicket

open FiniteDyadicRounding
open scoped Classical

/-- The two separate physical comparators use independent fair tickets. -/
def nativeSourceTicketDraw (K d m : ℕ) (a : Fin m × Fin m) : Bool × Option SourceDefectFamily :=
  (decide (a.1.val < m*d/(2*K)),sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1)

private theorem nativeMarkTicket_sum (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K) (b : Bool) :
    (∑ x : Fin m, if decide (x.val < m*d/(2*K)) = b then (1 : ℝ)/m else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false b := by
  let T := m*d/(2*K)
  have hT : T ≤ m := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (2*K)]
    exact Nat.mul_le_mul_left m (by omega)
  let chosen : Finset (Fin m) := Finset.univ.filter fun x => x.val < T
  have hCard : chosen.card = T := by
    change (Finset.univ.filter fun x : Fin m => x.val < T).card = T
    rw [← Fintype.card_subtype]
    let e : {x : Fin m // x.val < T} ≃ Fin T :=
      ⟨fun x => ⟨x.val.val,x.property⟩, fun x => ⟨⟨x.val,x.isLt.trans_le hT⟩,x.isLt⟩,
        fun x => Subtype.ext (Fin.ext rfl),fun x => Fin.ext rfl⟩
    rw [Fintype.card_congr e,Fintype.card_fin]
  have hTrue : (∑ x : Fin m, if x.val < T then (1 : ℝ)/m else 0) = (T : ℝ)/m := by
    rw [← Finset.sum_filter]
    change (∑ _ ∈ chosen, (1 : ℝ)/m) = _
    simp only [Finset.sum_const,hCard,nsmul_eq_mul,mul_one_div]
  have hSumTrue : (∑ x : Fin m, if decide (x.val < T) = true then (1 : ℝ)/m else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false true := by
    simp only [decide_eq_true_eq,law,sourceMarkTicketCount_true]
    exact hTrue
  cases b with
  | true => exact hSumTrue
  | false =>
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hMass : (∑ x : Fin m, if decide (x.val < T) = false then (1 : ℝ)/m else 0) +
        (∑ x : Fin m, if decide (x.val < T) = true then (1 : ℝ)/m else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hAt (x : Fin m) :
          ((if decide (x.val < T) = false then (1 : ℝ)/m else 0) +
            if decide (x.val < T) = true then (1 : ℝ)/m else 0) = (1 : ℝ)/m := by
        cases decide (x.val < T) <;> simp
      simp only [hAt,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div,
        div_self hmR.ne']
    have hRate : (d : ℝ)/(2*K) ∈ Set.Icc 0 1 := by
      constructor
      · positivity
      by_cases hK : K = 0
      · simp [hK]
      · apply (div_le_one (by positivity : (0 : ℝ) < 2*(K : ℝ))).mpr
        have hdR : (d : ℝ) ≤ K := by exact_mod_cast hd
        linarith
    have hNorm := law_sum m hm (sourceMarkCoin ((d : ℝ)/(2*K))) false
      (sourceMarkCoin_nonneg _ hRate.1 hRate.2) (sourceMarkCoin_sum _)
    rw [Fintype.sum_bool] at hNorm
    rw [hSumTrue] at hMass
    linarith only [hMass,hNorm]

/-- Exact physical probability of both output banks at a retained slot. -/
theorem nativeSourceTicketDraw_mass (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K)
    (pair : Bool × Option SourceDefectFamily) :
    (∑ a : Fin m × Fin m, if nativeSourceTicketDraw K d m a = pair then ((1 : ℝ)/m)^2 else 0) =
      law m (sourceMarkCoin ((d : ℝ)/(2*K))) false pair.1 * ((sourceDefectFamilyTicketCount m pair.2 : ℝ)/m) := by
  let mark (x : Fin m) := if decide (x.val < m*d/(2*K)) = pair.1 then (1 : ℝ)/m else 0
  let family (x : Fin m) := if sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m x).1 = pair.2 then
      (1 : ℝ)/m else 0
  have hAt (a : Fin m × Fin m) : (if nativeSourceTicketDraw K d m a = pair then ((1 : ℝ)/m)^2 else 0) =
      mark a.1 * family a.2 := by
    have hPair : nativeSourceTicketDraw K d m a = pair ↔
        decide (a.1.val < m*d/(2*K)) = pair.1 ∧
        sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1 = pair.2 := by
      cases pair
      simp only [nativeSourceTicketDraw,Prod.mk.injEq]
    simp only [hPair,mark,family]
    by_cases hMark : decide (a.1.val < m*d/(2*K)) = pair.1 <;>
      by_cases hFamily : sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket m a.2).1 = pair.2 <;>
      simp [hMark,hFamily,pow_two]
  simp only [hAt,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  unfold mark family
  rw [nativeMarkTicket_sum _ _ _ hm hd,sourceDefectFamilyTicket_mass,← sourceDefectFamilyTicketCount_eq]

/-- The complete protected mark and family tape has the product law of
the original integer comparators. No normalization by an observed
outcome or by the source score is used here. -/
theorem nativeSourceTicketTape_mass (m K d : ℕ) (hm : 0 < m) (hd : d ≤ K)
    (tape : Fin K → Bool × Option SourceDefectFamily) :
    (∑ a : Fin K → Fin m × Fin m, if ∀ i, nativeSourceTicketDraw K d m (a i) = tape i then
      ((1 : ℝ)/m)^(2*K) else 0) =
      ∏ i, law m (sourceMarkCoin ((d : ℝ)/(2*K))) false (tape i).1 *
        ((sourceDefectFamilyTicketCount m (tape i).2 : ℝ)/m) := by
  let slot (i : Fin K) (a : Fin m × Fin m) :=
    if nativeSourceTicketDraw K d m a = tape i then ((1 : ℝ)/m)^2 else 0
  have hProduct (a : Fin K → Fin m × Fin m) : (∏ i, slot i (a i)) =
      if ∀ i, nativeSourceTicketDraw K d m (a i) = tape i then ((1 : ℝ)/m)^(2*K) else 0 := by
    simp only [slot,Fintype.prod_ite_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
  simp_rw [← hProduct]
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  exact nativeSourceTicketDraw_mass m K d hm hd (tape i)

end QSampVerif.SourceMarkNativeTicket
