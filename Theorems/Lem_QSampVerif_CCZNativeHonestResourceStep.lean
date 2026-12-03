import Theorems.Lem_QSampVerif_CCZNativeHonestResourceTail

set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 900000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode HNTest
open scoped BigOperators

private theorem splitPendingProduct {J : Type*} [Fintype J] (round : ℕ)
    (opens : J → ℕ) (factor : J → ℂ) :
    (∏ j, if round ≤ opens j then factor j else 1) =
      (∏ j, if round = opens j then factor j else 1) *
      (∏ j, if round + 1 ≤ opens j then factor j else 1) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy round (opens j) with h | h | h
  · rw [if_pos (Nat.le_of_lt h),if_neg (ne_of_lt h),if_pos (show round + 1 ≤ opens j from h),one_mul]
  · rw [if_pos (h ▸ Nat.le_refl round),if_pos h,if_neg (by omega : ¬ round + 1 ≤ opens j),mul_one]
  · rw [if_neg (Nat.not_le_of_lt h),if_neg (ne_of_gt h),if_neg (by omega : ¬ round + 1 ≤ opens j),one_mul]

private theorem uniqueOpeningProduct {J : Type*} [Fintype J] (round : ℕ)
    (opens : J → ℕ) (factor : J → ℂ) (j : J) (hj : round = opens j)
    (hinj : Function.Injective opens) : (∏ k, if round = opens k then factor k else 1) = factor j := by
  classical
  rw [Finset.prod_eq_single j]
  · exact if_pos hj
  · intro k _ hk
    exact if_neg (fun h => hk (hinj (h.symm.trans hj)))
  · simp

private theorem noOpeningProduct {J : Type*} [Fintype J] (round : ℕ)
    (opens : J → ℕ) (factor : J → ℂ) (h : ∀ j, round ≠ opens j) :
    (∏ j, if round = opens j then factor j else 1) = 1 := by
  simp [h]

theorem openHadamard_injective : Function.Injective (fun h => (cczUseOpenHadamard h).val) := by
  decide

theorem openControl_injective : Function.Injective (fun g => (cczUseControlCut g).val) := by
  decide

theorem openHadamard_ne_control (h : Fin 4) (g : Fin 3) :
    (cczUseOpenHadamard h).val ≠ (cczUseControlCut g).val := by
  revert h g
  decide

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
variable (π : Equiv.Perm (Positions v)) (H : Fin 4 → Fin 2 → Pad (Positions v))
variable (p q : Fin 3 → Fin 8 → Pad (Positions v)) (out : Fin 3 → Fin 4 → Pad (Positions v))

/-- Exact transition of the unopened-resource product at one literal
injection command. The equality is at each physical basis index. -/
theorem literalUseResourceTail_step (s : Fin 10) (x : Qubits ambient) :
    P.literalUseResourceTail node member split tracks i π H p q out s.castSucc x =
    ((∏ h : Fin 4, if s.val = (cczUseOpenHadamard h).val then P.literalUseHadamardColumn node member i π H h x else 1) *
     (∏ g : Fin 3, if s.val = (cczUseControlCut g).val then P.literalUseControlledColumn node member split tracks i π p q out g x else 1)) *
      P.literalUseResourceTail node member split tracks i π H p q out s.succ x := by
  let openH (h : Fin 4) := (cczUseOpenHadamard h).val
  let openC (g : Fin 3) := (cczUseControlCut g).val
  let F (h : Fin 4) := P.literalUseHadamardColumn node member i π H h x
  let G (g : Fin 3) := P.literalUseControlledColumn node member split tracks i π p q out g x
  change ((∏ h, if s.val ≤ openH h then F h else 1) * (∏ g, if s.val ≤ openC g then G g else 1)) =
    ((∏ h, if s.val = openH h then F h else 1) * (∏ g, if s.val = openC g then G g else 1)) *
    ((∏ h, if s.val + 1 ≤ openH h then F h else 1) * (∏ g, if s.val + 1 ≤ openC g then G g else 1))
  rw [splitPendingProduct s.val openH F,splitPendingProduct s.val openC G]
  exact mul_mul_mul_comm _ _ _ _

/-- One H resource is removed from the pending bank at its opening. -/
theorem literalUseResourceTail_hadamard (h : Fin 4) (x : Qubits ambient) :
    P.literalUseResourceTail node member split tracks i π H p q out (cczUseOpenHadamard h).castSucc x =
      P.literalUseHadamardColumn node member i π H h x *
        P.literalUseResourceTail node member split tracks i π H p q out (cczUseOpenHadamard h).succ x := by
  rw [P.literalUseResourceTail_step node member split tracks i π H p q out (cczUseOpenHadamard h) x]
  rw [uniqueOpeningProduct _ (fun h => (cczUseOpenHadamard h).val)
    (fun h => P.literalUseHadamardColumn node member i π H h x) h rfl openHadamard_injective]
  rw [noOpeningProduct _ (fun g => (cczUseControlCut g).val)
    (fun g => P.literalUseControlledColumn node member split tracks i π p q out g x) (openHadamard_ne_control h),mul_one]

/-- One selected controlled resource is removed from the pending bank at
its opening, including its two authenticated lower zero tracks. -/
theorem literalUseResourceTail_controlled (g : Fin 3) (x : Qubits ambient) :
    P.literalUseResourceTail node member split tracks i π H p q out (cczUseControlCut g).castSucc x =
      P.literalUseControlledColumn node member split tracks i π p q out g x *
        P.literalUseResourceTail node member split tracks i π H p q out (cczUseControlCut g).succ x := by
  rw [P.literalUseResourceTail_step node member split tracks i π H p q out (cczUseControlCut g) x]
  rw [uniqueOpeningProduct _ (fun g => (cczUseControlCut g).val)
    (fun g => P.literalUseControlledColumn node member split tracks i π p q out g x) g rfl openControl_injective]
  rw [noOpeningProduct _ (fun h => (cczUseOpenHadamard h).val)
    (fun h => P.literalUseHadamardColumn node member i π H h x) (fun h => (openHadamard_ne_control h g).symm),one_mul]

/-- A direct data read merely advances the clock of the pending product. -/
theorem literalUseResourceTail_direct (s : Fin 10)
    (hH : ∀ h, s.val ≠ (cczUseOpenHadamard h).val)
    (hC : ∀ g, s.val ≠ (cczUseControlCut g).val) (x : Qubits ambient) :
    P.literalUseResourceTail node member split tracks i π H p q out s.castSucc x =
      P.literalUseResourceTail node member split tracks i π H p q out s.succ x := by
  rw [P.literalUseResourceTail_step node member split tracks i π H p q out s x]
  rw [noOpeningProduct _ (fun h => (cczUseOpenHadamard h).val)
    (fun h => P.literalUseHadamardColumn node member i π H h x) hH]
  rw [noOpeningProduct _ (fun g => (cczUseControlCut g).val)
    (fun g => P.literalUseControlledColumn node member split tracks i π p q out g x) hC,one_mul,one_mul]

theorem literalUseResourceTail_done (x : Qubits ambient) :
    P.literalUseResourceTail node member split tracks i π H p q out (Fin.last 10) x = 1 := by
  have hH (h : Fin 4) : ¬ 10 ≤ (cczUseOpenHadamard h).val :=
    Nat.not_le_of_lt (cczUseOpenHadamard h).isLt
  have hC (g : Fin 3) : ¬ 10 ≤ (cczUseControlCut g).val :=
    Nat.not_le_of_lt (cczUseControlCut g).isLt
  simp only [literalUseResourceTail,Fin.val_last,hH,hC,if_false,Finset.prod_const_one,one_mul]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
