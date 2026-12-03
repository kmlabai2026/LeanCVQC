import Theorems.Lem_QSampVerif_CCZNativePlacedUseLayer

set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators

namespace CCZGlobalPreparationLayout

private theorem packetCipher_mul_const {v n : ℕ} (gates : List (CipherPacketGate n))
    (f : RegisterBasis v n → Unit → ℂ) (c : ℂ) :
    runPacketCipher gates (fun a r => f a r * c) = fun a r => runPacketCipher gates f a r * c := by
  induction gates generalizing f with
  | nil => rfl
  | cons G gs ih =>
    have hg : applyPacketGate G (fun a r => f a r * c) = fun a r => applyPacketGate G f a r * c := by
      cases G with
      | cnot => rfl
      | hadamard r =>
        funext a t
        simp only [applyPacketGate,physicalPacketFourierAt,TrapCode.fourier,← mul_assoc,← Finset.sum_mul]
    simp only [runPacketCipher,List.foldl_cons]
    rw [hg]
    exact ih (applyPacketGate G f)

private theorem useBankProjectedPrefix_mul_const {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Unit → ℂ)
    (c : ℂ) (endAt : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw (fun a r => φ a r * c) endAt =
      fun a r => useBankProjectedPrefix node member split tracks i raw φ endAt a r * c := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep
    rw [packetCipher_mul_const]
    funext a r
    split <;> simp only [zero_mul]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- Joint tensor of the fourteen original banks and a spectator amplitude
on the remaining physical coordinates. -/
noncomputable def useBankProduct (f : Fin 14 → BankBasis v → ℂ) (η : QState ambient) : QState ambient :=
  fun x => (∏ i, f i (ambientPacketBasis (P.useBankPlace node member i) x).1) * η x

/-- The retained pure branch on one original full bank. Reports stay in
that bank's physical basis coordinates. -/
noncomputable def useBankBranch (raw : Fin 14 → UseBankReports v) (i : Fin 14) (f : BankBasis v → ℂ) : BankBasis v → ℂ :=
  fun a => useBankProjectedPrefix node member split tracks i (raw i) (fun b (_ : Unit) => f b) 10 a ()

private theorem useBankProduct_slice (raw : Fin 14 → UseBankReports v) (f : Fin 14 → BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) (i : Fin 14) :
    (fun x => useBankProjectedPrefix node member split tracks i (raw i)
      (fun a (_ : Unit) => P.useBankProduct node member f η (P.replaceUseBank node member i x a)) 10
        (ambientPacketBasis (P.useBankPlace node member i) x).1 ()) =
      P.useBankProduct node member (Function.update f i (useBankBranch node member split tracks raw i (f i))) η := by
  funext x
  let bank (j : Fin 14) := ambientPacketBasis (P.useBankPlace node member j)
  let c := (∏ j ∈ (Finset.univ.erase i), f j (bank j x).1) * η x
  have hc (a : BankBasis v) : P.useBankProduct node member f η (P.replaceUseBank node member i x a) = f i a * c := by
    unfold useBankProduct
    rw [hη i x a,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have ht : (bank i (P.replaceUseBank node member i x a)).1 = a :=
      congrArg Prod.fst (Equiv.apply_symm_apply (bank i) (a,(bank i x).2))
    rw [ht,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [P.replaceUseBank_other node member i j (Finset.ne_of_mem_erase hj).symm]
  simp only [hc,useBankProjectedPrefix_mul_const]
  unfold useBankProduct useBankBranch
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self,mul_assoc]
  congr 2
  unfold c
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product-form initial state evolves to the tensor of the fourteen
literal physical branch outputs while preserving the spectator amplitude. -/
theorem projectNodeUseLayer_product (raw : Fin 14 → UseBankReports v) (f : Fin 14 → BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    P.projectNodeUseLayer node member split tracks raw (P.useBankProduct node member f η) =
      P.useBankProduct node member (fun i => useBankBranch node member split tracks raw i (f i)) η := by
  rw [P.projectNodeUseLayer_slice]
  let L (φ : QState ambient) (i : Fin 14) (x : Qubits ambient) := useBankProjectedPrefix node member split tracks i (raw i)
    (fun a (_ : Unit) => φ (P.replaceUseBank node member i x a)) 10
      (ambientPacketBasis (P.useBankPlace node member i) x).1 ()
  let F (l : List (Fin 14)) (f : Fin 14 → BankBasis v → ℂ) (i : Fin 14) :=
    if i ∈ l then useBankBranch node member split tracks raw i (f i) else f i
  have hRun (l : List (Fin 14)) (hl : l.Nodup) (f : Fin 14 → BankBasis v → ℂ) :
      l.foldl L (P.useBankProduct node member f η) = P.useBankProduct node member (F l f) η := by
    induction l generalizing f with
    | nil =>
      simp only [F,List.foldl_nil,List.not_mem_nil,if_false]
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldl_cons,show L (P.useBankProduct node member f η) i =
        P.useBankProduct node member (Function.update f i (useBankBranch node member split tracks raw i (f i))) η from
          P.useBankProduct_slice node member split tracks raw f η hη i,ih hl.2]
      congr 1
      funext j
      by_cases he : j = i
      · subst j
        simp only [F,hl.1,if_false,Function.update_self,List.mem_cons,true_or,if_true]
      · simp only [F,List.mem_cons,he,false_or,Function.update_of_ne he]
  change (List.finRange 14).foldl L (P.useBankProduct node member f η) = _
  rw [hRun _ (List.nodup_finRange 14)]
  simp only [F,List.mem_finRange,if_true]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
