import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads
import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderOutput

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private noncomputable def decoderPrefixInput {v : ℕ} (k : ℕ) (x : Fin k → Report v)
    (a : RegisterBasis v 42) : RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm
    ((fun j => if h : j.val < k then x ⟨j.val,h⟩ else a (originalDecoderDataSlots j)),
      fun i => a i.val)

private theorem decoderPrefixInput_zero {v : ℕ} (x : Fin 0 → Report v) (a : RegisterBasis v 42) :
    decoderPrefixInput 0 x a = a := by
  unfold decoderPrefixInput
  simp only [Nat.not_lt_zero]
  exact (selectedRegister originalDecoderDataSlots (Report v)).symm_apply_apply a

private theorem decoderPrefixInput_succ {v k : ℕ} (hk : k < 11) (a : RegisterBasis v 42)
    (t : Fin k → Report v) (x : Report v) :
    decoderPrefixInput k t (Function.update a (decoderHData ⟨k,hk⟩) x) =
      decoderPrefixInput (k+1) (Fin.snoc t x) a := by
  let j : Fin 11 := ⟨k,hk⟩
  let E := selectedRegister originalDecoderDataSlots (Report v)
  apply E.injective
  unfold decoderPrefixInput
  change E (E.symm _) = E (E.symm _)
  rw [E.apply_symm_apply,E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change (if h : i.val < k then t ⟨i.val,h⟩ else Function.update a (decoderHData j) x (decoderHData i)) =
      if h : i.val < k+1 then Fin.snoc (α := fun _ => Report v) t x ⟨i.val,h⟩ else a (decoderHData i)
    by_cases hi : i.val < k
    · rw [dif_pos hi,dif_pos (by omega : i.val < k+1)]
      change t ⟨i.val,hi⟩ = Fin.snoc (α := fun _ => Report v) t x (⟨i.val,hi⟩ : Fin k).castSucc
      rw [Fin.snoc_castSucc]
    · have hle : k ≤ i.val := Nat.le_of_not_gt hi
      by_cases hEq : i.val = k
      · have e : i = j := Fin.ext hEq
        subst i
        change (if h : k < k then t ⟨k,h⟩ else Function.update a (decoderHData j) x (decoderHData j)) =
          if h : k < k+1 then Fin.snoc (α := fun _ => Report v) t x ⟨k,h⟩ else a (decoderHData j)
        rw [dif_neg (Nat.lt_irrefl k),dif_pos (Nat.lt_succ_self k),Function.update_self]
        exact (Fin.snoc_last (α := fun _ => Report v) x t).symm
      · rw [dif_neg hi,dif_neg (by omega : ¬ i.val < k+1)]
        exact Function.update_of_ne (fun h => hEq (congrArg Fin.val (originalDecoderDataSlots.injective h))) _ _
  · funext i
    exact Function.update_of_ne (fun h => i.2 ⟨j,h.symm⟩) _ _

private noncomputable def decoderPhysicalBellKernel {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (j : Fin 11) (z a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign ((raw j).1 ⬝ᵥ z) *
    encryptedHadamardResource v π (p j).1 (p j).2 ((raw j).2+z) a

private theorem decoderWorkingPrefix_sum {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (k : ℕ) (hk : k ≤ 11)
    (a : RegisterBasis v 42) (r : Ref) :
    decoderWorkingPrefix π p raw φ ⟨k,by omega⟩ a r =
      ∑ t : Fin k → Report v, (∏ i : Fin k,
        decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le hk⟩ (t i) (a (decoderHData ⟨i.val,i.isLt.trans_le hk⟩))) *
          φ (decoderPrefixInput k t a) r := by
  induction k generalizing a with
  | zero =>
    change decoderWorkingPrefix π p raw φ 0 a r = _
    simp only [decoderWorkingPrefix,Fin.induction_zero,Fin.prod_univ_zero,decoderPrefixInput_zero,one_mul]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
  | succ k ih =>
    have hlt : k < 11 := by omega
    let g : Fin 11 := ⟨k,hlt⟩
    let e : Report v × (Fin k → Report v) ≃ (Fin (k+1) → Report v) :=
      Fin.snocEquiv (fun _ => Report v)
    change decoderWorkingPrefix π p raw φ g.succ a r = _
    rw [← e.sum_comp _ ,Fintype.sum_prod_type]
    simp only [decoderWorkingPrefix,Fin.induction_succ]
    change physicalHadamardAt v 42 π (decoderHData g) (p g).1 (p g).2 (raw g)
      (decoderWorkingPrefix π p raw φ g.castSucc) a r = _
    unfold physicalHadamardAt TrapCode.fourier
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hPrev := ih (Nat.le_of_lt hlt) (Function.update a (decoderHData g) z)
    change decoderWorkingPrefix π p raw φ g.castSucc (Function.update a (decoderHData g) z) r = _ at hPrev
    rw [hPrev]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have he : e (z,t) = Fin.snoc t z := rfl
    rw [he,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    rw [← decoderPrefixInput_succ hlt]
    have hProduct : (∏ i : Fin k,
        decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i)
          (Function.update a (decoderHData g) z (decoderHData ⟨i.val,i.isLt.trans_le (by omega)⟩))) =
      ∏ i : Fin k, decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i)
        (a (decoderHData ⟨i.val,i.isLt.trans_le (by omega)⟩)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply congrArg (decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i))
      apply Function.update_of_ne
      intro heq
      have hg : i.val = k := congrArg Fin.val (originalDecoderDataSlots.injective heq)
      exact i.isLt.ne hg
    rw [hProduct]
    change _ = _
    simp only [decoderPhysicalBellKernel,Fin.val_castSucc,Fin.val_last]
    exact (show ∀ A B C D E : ℂ, A * (B * ((C*D)*E)) = (C*(A*B*E))*D by intros; ring) _ _ _ _ _

/-- The original eleven addressed H reads agree with the full native
parallel Bell contraction on the same output data/receiver chart. -/
theorem originalDecoderWorkingPrefix_measureRawPairs {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let ψ (b : Fin 11 → BellRecord v) (_ : Unit) :=
      let x := (selectedRegister originalDecoderDataSlots (Report v)).symm
        (fun j => (b j).1,fun i => a i.val)
      φ x r * ∏ j, encryptedHadamardResource v π (p j).1 (p j).2
        (b j).2 (a (decoderHData j))
    decoderWorkingPrefix π p raw φ 11 a r = measureRawPairs v 11 ψ raw () := by
  intro ψ
  have h := decoderWorkingPrefix_sum π p raw φ 11 le_rfl a r
  change decoderWorkingPrefix π p raw φ 11 a r = _ at h
  rw [h]
  unfold measureRawPairs
  apply Finset.sum_congr rfl
  intro t _
  have hT : decoderPrefixInput 11 t a =
      (selectedRegister originalDecoderDataSlots (Report v)).symm (t,fun i => a i.val) := by
    unfold decoderPrefixInput
    congr
    funext j
    exact dif_pos j.isLt
  rw [hT]
  simp only [decoderPhysicalBellKernel,ψ,Fin.eta]
  let coeff (j : Fin 11) := plusTrapScale (Positions v) * sign ((raw j).1 ⬝ᵥ t j)
  let resource (j : Fin 11) := encryptedHadamardResource v π (p j).1 (p j).2 ((raw j).2+t j) (a (decoderHData j))
  let value := φ ((selectedRegister originalDecoderDataSlots (Report v)).symm (t,fun i => a i.val)) r
  change (∏ j, coeff j * resource j) * value = (∏ j, coeff j) * (value * ∏ j, resource j)
  rw [Finset.prod_mul_distrib,mul_assoc,mul_comm (∏ j, resource j) value]

end QSampVerif.TriorthogonalCCZ
