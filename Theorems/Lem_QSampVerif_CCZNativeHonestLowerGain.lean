import Theorems.Lem_QSampVerif_CCZNativeHonestPrefixLift
import Theorems.Lem_QSampVerif_CCZNativeHonestResourceStep

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode HNTest
open scoped BigOperators

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The physical lower-track read at a selected controlled site. -/
noncomputable def literalUseLower (x : Qubits ambient) (g : Fin 3) (r : Fin 2) : Report v :=
  fun p => packetBit (x (P.place (.inr (node,savedUseLowerPacket i (member node i) g r),finProdFinEquiv p)))

theorem literalUseLower_eq_bank (x : Qubits ambient) (g : Fin 3) (r : Fin 2) :
    P.literalUseLower node member i x g r =
      useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g r := by
  funext p
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  rfl

/-- The already accumulated controlled coefficients remain indexed by
their actual coherent parked output registers. -/
noncomputable def literalUseLowerGain (k : Fin 3 → (Fin 2 → Report v) → ℂ)
    (n : Fin 11) (x : Qubits ambient) : ℂ :=
  ∏ g : Fin 3, if (cczUseControlCut g).val < n.val then k g (P.literalUseLower node member i x g) else 1

theorem preservesUseMultiplier_lowerGain (s : Fin 10) (k : Fin 3 → (Fin 2 → Report v) → ℂ) :
    P.PreservesUseMultiplier node member split tracks i s (P.literalUseLowerGain node member i k s.castSucc) := by
  let R := {g : Fin 3 // (cczUseControlCut g).val < s.val} → Fin 2 → Report v
  let F (a : R) : ℂ := ∏ g : Fin 3, if h : (cczUseControlCut g).val < s.val then k g (a ⟨g,h⟩) else 1
  have hGain :
      P.literalUseLowerGain node member i k s.castSucc = (fun x => F (P.priorUseLowerBasis node member i s x)) := by
    funext x
    unfold literalUseLowerGain F
    apply Finset.prod_congr rfl
    intro g _
    by_cases h : (cczUseControlCut g).val < s.val
    · rw [if_pos (show (cczUseControlCut g).val < s.castSucc.val from h),dif_pos h]
      rfl
    · rw [if_neg (show ¬ (cczUseControlCut g).val < s.castSucc.val from h),dif_neg h]
  rw [hGain]
  exact P.preservesUseMultiplier_priorLower node member split tracks i s F

/-- Before any controlled correction the history amplitude is empty. -/
theorem literalUseLowerGain_empty (k : Fin 3 → (Fin 2 → Report v) → ℂ)
    (n : Fin 11) (h : ∀ g, n.val ≤ (cczUseControlCut g).val) (x : Qubits ambient) :
    P.literalUseLowerGain node member i k n x = 1 := by
  unfold literalUseLowerGain
  have hh (g : Fin 3) : ¬ (cczUseControlCut g).val < n.val := Nat.not_lt_of_ge (h g)
  simp only [hh,if_false,Finset.prod_const_one]

/-- The next controlled Bell coefficient enters the history exactly once,
in its original lower-pair coordinates. -/
theorem literalUseLowerGain_controlled (g : Fin 3) (k : Fin 3 → (Fin 2 → Report v) → ℂ) (x : Qubits ambient) :
    P.literalUseLowerGain node member i k (cczUseControlCut g).succ x =
      k g (P.literalUseLower node member i x g) * P.literalUseLowerGain node member i k (cczUseControlCut g).castSucc x := by
  let j := (cczUseControlCut g).val
  let opens (t : Fin 3) := (cczUseControlCut t).val
  let F (t : Fin 3) := k t (P.literalUseLower node member i x t)
  change (∏ t, if opens t < j + 1 then F t else 1) = F g * (∏ t, if opens t < j then F t else 1)
  have hOne : (∏ t, if opens t = j then F t else 1) = F g := by
    rw [Finset.prod_eq_single g]
    · exact if_pos rfl
    · intro t _ ht
      exact if_neg (fun h => ht (openControl_injective h))
    · simp
  rw [← hOne,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rcases lt_trichotomy (opens t) j with h | h | h
  · rw [if_pos (Nat.lt_succ_of_lt h),if_neg (ne_of_lt h),if_pos h,one_mul]
  · rw [if_pos (show opens t < j + 1 by omega),if_pos h,if_neg (by omega : ¬ opens t < j),mul_one]
  · rw [if_neg (by omega : ¬ opens t < j + 1),if_neg (ne_of_gt h),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h)),one_mul]

/-- A command that does not consume a controlled member preserves the full
history amplitude, with its already executed coordinates unchanged. -/
theorem literalUseLowerGain_other (s : Fin 10) (h : ∀ g, s.val ≠ (cczUseControlCut g).val)
    (k : Fin 3 → (Fin 2 → Report v) → ℂ) (x : Qubits ambient) :
    P.literalUseLowerGain node member i k s.succ x = P.literalUseLowerGain node member i k s.castSucc x := by
  unfold literalUseLowerGain
  apply Finset.prod_congr rfl
  intro g _
  have hv : s.succ.val = s.val + 1 := rfl
  have hc : s.castSucc.val = s.val := rfl
  rw [hv,hc]
  refine if_congr ?_ rfl rfl
  have hg := h g
  omega

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
