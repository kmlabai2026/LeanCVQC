import Theorems.Lem_QSampVerif_ProtocolTargetCCZPreparedMembers
import Theorems.Lem_QSampVerif_CCZNativeHadamardResourceNorm

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ
open CCZInjection Distillation GardenHose PauliBinary
open scoped BigOperators Classical

private theorem targetHadamardPair_weight {v : ℕ} (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v)) :
    (∑ r : BellRecord v, ‖encryptedHadamardResource v π p q r.1 r.2‖ ^ 2) = 1 := by
  let e : Report v ≃ Report v := (Equiv.addRight p.x).trans (Equiv.arrowCongr π.symm (Equiv.refl _))
  have hShift (a : Report v) : e a = rawZIndex π p a := rfl
  have hEntry (r : BellRecord v) :
      ‖encryptedHadamardResource v π p q r.1 r.2‖ ^ 2 =
      ‖hadamardOutputResource v π q (e r.1) r.2‖ ^ 2 := by
    have hSign (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
      by_cases hb : b = 0 <;> simp [PauliBinary.sign,hb]
    rw [encryptedHadamardResource_outputOnly,hShift,norm_mul,hSign,one_mul]
  simp only [hEntry]
  exact (Equiv.sum_comp (e.prodCongr (Equiv.refl _))
    (fun r : BellRecord v => ‖hadamardOutputResource v π q r.1 r.2‖ ^ 2)).trans
    (hadamardOutputResource_weight v π q)

private theorem targetZeroCipher_weight {v : ℕ} (π : Equiv.Perm (Positions v)) (key : Pad (Positions v)) :
    (∑ r : Report v, ‖cipherBasis v π key false r‖ ^ 2) = 1 := by
  unfold cipherBasis
  rw [encrypt_preserves_weight,encodeWithTraps_preserves_weight,Fintype.sum_bool]
  norm_num

private noncomputable def targetAuxBasis (v : ℕ) :
    (UseBankAux → Report v) ≃ (Fin 4 → BellRecord v) ×
      ((Fin 3 → Bool → GadgetMemberEndpoint 2 → Report v) × (Fin 3 → Fin 2 → Report v)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finTwoArrowEquiv _)).prodCongr
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ =>
           (Equiv.arrowCongr (Equiv.prodAssoc _ _ _) (Equiv.refl _)).trans (Equiv.curry _ _ _))).prodCongr
          (Equiv.curry _ _ _))))

private theorem targetAuxBasis_apply {v : ℕ} (x : UseBankAux → Report v) :
    targetAuxBasis v x =
      (fun g => (x (.inl (g,0)),x (.inl (g,1))),
       (fun g b p => x (.inr (.inl (g,((b,p.1),p.2)))),
        fun g s => x (.inr (.inr (g,s))))) := rfl

/-- All actual fresh H, decorated controlled members and lower zero
packets have unit mass together for the original recorded pad table. -/
theorem targetCCZPreparedAux_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (key : UseBankPacket → Pad (Positions v)) (incoming : Fin 6 → Report v) :
    (∑ a : UseBankAux → Report v,
      ‖targetCCZPreparedAuxColumn π key (Sum.elim incoming a ∘ useBankPacketIndex.symm)‖ ^ 2) = 1 := by
  let H (g : Fin 4) (r : BellRecord v) := encryptedHadamardResource v π (key (.inr (.inl (g,0))))
    (key (.inr (.inl (g,1)))) r.1 r.2
  let M (g : Fin 3) (b : Bool) (x : GadgetMemberEndpoint 2 → Report v) := indexedCipherColumn π
    (key ∘ targetUseMemberPacket g b) (decoratedRoutedMember b 0 1) x
  let Z (g : Fin 3) (s : Fin 2) (x : Report v) := cipherBasis v π (key (targetUseLowerPacket g s)) false x
  let weight (a : (Fin 4 → BellRecord v) × ((Fin 3 → Bool → GadgetMemberEndpoint 2 → Report v) ×
      (Fin 3 → Fin 2 → Report v))) :=
    (∏ g, ‖H g (a.1 g)‖ ^ 2) * ((∏ g, ∏ b, ‖M g b (a.2.1 g b)‖ ^ 2) * (∏ g, ∏ s, ‖Z g s (a.2.2 g s)‖ ^ 2))
  have hAt (a : UseBankAux → Report v) :
      ‖targetCCZPreparedAuxColumn π key (Sum.elim incoming a ∘ useBankPacketIndex.symm)‖ ^ 2 = weight (targetAuxBasis v a) := by
    have hMember (g : Fin 3) (b : Bool) :
        (Sum.elim incoming a ∘ useBankPacketIndex.symm) ∘ useBankPacketIndex ∘ targetUseMemberPacket g b =
          fun p => a (.inr (.inl (g,((b,p.1),p.2)))) := by
      funext p
      simp only [Function.comp_apply,Equiv.symm_apply_apply,targetUseMemberPacket,Sum.elim_inr]
    simp only [targetCCZPreparedAuxColumn,targetAuxBasis_apply,weight,H,M,Z,hMember,Function.comp_apply,
      Equiv.symm_apply_apply,Sum.elim_inr,targetUseLowerPacket,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
    rw [Finset.prod_mul_distrib]
  simp only [hAt]
  rw [Equiv.sum_comp (targetAuxBasis v) weight]
  simp only [weight,Fintype.sum_prod_type,← Finset.mul_sum]
  have hZ : (∑ x : Fin 3 → Fin 2 → Report v, ∏ g, ∏ s, ‖Z g s (x g s)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (g : Fin 3) (row : Fin 2 → Report v) => ∏ s, ‖Z g s (row s)‖ ^ 2)]
    apply Finset.prod_eq_one
    intro g _
    rw [← Fintype.prod_sum (fun (s : Fin 2) (z : Report v) => ‖Z g s z‖ ^ 2)]
    simp only [Z,targetZeroCipher_weight,Finset.prod_const_one]
  have hM : (∑ x : Fin 3 → Bool → GadgetMemberEndpoint 2 → Report v, ∏ g, ∏ b, ‖M g b (x g b)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (g : Fin 3) (row : Bool → GadgetMemberEndpoint 2 → Report v) =>
      ∏ b, ‖M g b (row b)‖ ^ 2)]
    apply Finset.prod_eq_one
    intro g _
    rw [← Fintype.prod_sum (fun (b : Bool) (z : GadgetMemberEndpoint 2 → Report v) => ‖M g b z‖ ^ 2)]
    simp only [M,targetUseMemberColumn_weight,Finset.prod_const_one]
  have hH : (∑ x : Fin 4 → BellRecord v, ∏ g, ‖H g (x g)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (g : Fin 4) (z : BellRecord v) => ‖H g z‖ ^ 2)]
    simp only [H,targetHadamardPair_weight,Finset.prod_const_one]
  simp only [hZ,hM,mul_one,hH]

end QSampVerif
