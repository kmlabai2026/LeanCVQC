import Theorems.Lem_QSampVerif_GadgetNativeResourceChart

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Classical

/-- Physical tensor encoding with the original endpoint labels as the finite
index type. This has the same `cipherBasis` kernels as `encodeRegister`. -/
noncomputable def indexedCipherColumn {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : I → Pad (Positions v)) (ψ : (I → Bool) → ℂ) (a : I → Report v) : ℂ :=
  ∑ b : I → Bool, (∏ i, cipherBasis v π (k i) (b i) (a i)) * ψ b

theorem indexedCipherColumn_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {v : ℕ}
    (e : I ≃ J) (π : Equiv.Perm (Positions v)) (k : J → Pad (Positions v))
    (ψ : (J → Bool) → ℂ) (a : J → Report v) :
    indexedCipherColumn π (k ∘ e) (fun b => ψ (b ∘ e.symm)) (a ∘ e) = indexedCipherColumn π k ψ a := by
  unfold indexedCipherColumn
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp E (fun b => (∏ j, cipherBasis v π (k j) (b j) (a j)) * ψ b)]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i, cipherBasis v π (k (e i)) (b i) (a (e i))) * ψ (b ∘ e.symm) =
    (∏ j, cipherBasis v π (k j) ((b ∘ e.symm) j) (a j)) * ψ (b ∘ e.symm)
  rw [← Equiv.prod_comp e (fun j => cipherBasis v π (k j) ((b ∘ e.symm) j) (a j))]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem indexedCipherColumn_product {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : I × J → Pad (Positions v))
    (ψ : I → (J → Bool) → ℂ) (a : I × J → Report v) :
    indexedCipherColumn π k (fun b => ∏ i, ψ i (fun j => b (i,j))) a =
      ∏ i, indexedCipherColumn π (fun j => k (i,j)) (ψ i) (fun j => a (i,j)) := by
  unfold indexedCipherColumn
  dsimp only
  let E := Equiv.curry I J Bool
  rw [← Equiv.sum_comp E.symm (fun b : I × J → Bool =>
    (∏ u, cipherBasis v π (k u) (b u) (a u)) * ∏ i, ψ i (fun j => b (i,j)))]
  simp only [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => (∏ j, cipherBasis v π (k (i,j)) (b j) (a (i,j))) * ψ i b)).symm

/-- The indexed two-endpoint encoding is the physical pair encoding. -/
theorem indexedCipherColumn_pair {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin 2 → Pad (Positions v)) (a : Fin 2 → Report v) (P : Bool → Bool → ℂ) :
    indexedCipherColumn π k (fun b => P (b 0) (b 1)) a =
      encodedPair v π (k 0) (k 1) (fun b (_ : Unit) => P b.1 b.2) (a 0) (a 1) () := by
  rw [indexedCipherColumn,encodedPair_as_kernel, ← Equiv.sum_comp (finTwoArrowEquiv Bool)]
  apply Finset.sum_congr rfl
  intro b _
  rw [encodedPairKernel_eq_tensor,Fin.prod_univ_two]
  rfl

end QSampVerif.TrapCode

namespace QSampVerif.Distillation

open QAlgorithms TrapCode PauliBinary
open scoped Classical

private abbrev Block (v : ℕ) := 3 * 7 ^ v

noncomputable def slotLogical (isH : Bool) : Bool → Bool → ℂ :=
  if isH then hadamardPair else bellPairLogical

/-- The bare logical member at its actual private cross/straight routing. -/
noncomputable def bareRoutedMember (m : ℕ) (routeBit targetH : Bool) (z : GadgetMemberEndpoint m → Bool) : ℂ :=
  ∏ s : GadgetMemberSlot m, slotLogical (targetH && s.1 && s.2.1)
    (z (memberSwapEndpoint routeBit (s,0))) (z (memberSwapEndpoint routeBit (s,1)))

private theorem slot_pair_chart (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (a b : Report v) (isH : Bool) :
    encodedPair v π p q (fun y (_ : Unit) => slotLogical isH y.1 y.2) a b () =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) *
        (if isH then trapHadamardAmplitudes v else trapPairAmplitudes v false)
          (pairJoin ![flatTrapReport (rawZIndex π p a),flatTrapReport (rawZIndex π q b)]) := by
  cases isH with
  | true => exact encryptedHadamardResource_pairChart v π p q a b
  | false =>
    change encodedPair v π p q (fun y (_ : Unit) => bellPairLogical y.1 y.2) a b () =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) * trapPairAmplitudes v false _
    rw [encodedPair_as_kernel,trapPairAmplitudes_eq_pairKernel,Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [encodedPairKernel_eq_tensor,cipherBasis_frame_flat,cipherBasis_frame_flat, sign_add]
    ring

/-- Put each native physical word in the original distillation layout,
whose within-block coordinates are unpermuted. -/
def nativeGadgetMemberBasis {v m : ℕ} (π : Equiv.Perm (Positions v)) (a : GadgetMemberEndpoint m → Report v) :
    GadgetMemberBasis v m :=
  fun (e,j) => flatTrapReport (a e ∘ π) j

private theorem gadgetMember_slotCoordinates {v m : ℕ} (c : Bool) (s : GadgetMemberSlot m)
    (i : Fin 2) (j : Fin (Block v)) :
    memberSlotCoordinates v m c (s,finProdFinEquiv (i,j)) = (memberSwapEndpoint c (s,i),j) := by
  simp [memberSlotCoordinates]

private theorem memberNativePair_at {v m : ℕ} (c : Bool) (s : GadgetMemberSlot m)
    (p : GadgetMemberEndpoint m → Pad (Positions v)) (a : GadgetMemberEndpoint m → Report v)
    (π : Equiv.Perm (Positions v)) :
    let L := memberSwapEndpoint c (s,0)
    let R := memberSwapEndpoint c (s,1)
    (fun j => (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x))
        (memberSlotCoordinates v m c (s,j))) =
      pairJoin ![flatTrapReport (rawZIndex π (p L) (a L)),flatTrapReport (rawZIndex π (p R) (a R))] := by
  dsimp only
  funext j
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (Block v) ≃ _).surjective j
  rw [gadgetMember_slotCoordinates]
  have h := congrFun (pairBlock_pairJoin
    (![flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,0))) (a (memberSwapEndpoint c (s,0)))),
      flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,1))) (a (memberSwapEndpoint c (s,1))))] :
      Fin 2 → Fin (Block v) → ZMod 2) i) l
  change _ = pairBlock (pairJoin
    ![flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,0))) (a (memberSwapEndpoint c (s,0)))),
      flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,1))) (a (memberSwapEndpoint c (s,1))))]) i l
  rw [h]
  fin_cases i <;> rfl

private theorem sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.prod_insert hx,sign_add,ih]

/-- Before the terminal decoration, the actual selected member (including all
Pauli phases) is the same indexed trap encoding used inside the native circuit. -/
theorem indexedCipherColumn_bareRoutedMember {v m : ℕ} (routeBit targetH : Bool)
    (π : Equiv.Perm (Positions v)) (p : GadgetMemberEndpoint m → Pad (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    indexedCipherColumn π p (bareRoutedMember m routeBit targetH) a =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (p e).x))
        (nativeGadgetMemberBasis π (fun e => (p e).z)) (gadgetMemberPhysicalAmplitudes routeBit targetH)
        (nativeGadgetMemberBasis π a) := by
  let E := memberSwapEndpoint (m := m) routeBit
  let ω (e : GadgetMemberEndpoint m) := (p e).z ⬝ᵥ (a e + (p e).x)
  have h := indexedCipherColumn_reindex E π p (bareRoutedMember m routeBit targetH) a
  have hPlain (b : GadgetMemberEndpoint m → Bool) : bareRoutedMember m routeBit targetH (b ∘ E.symm) =
      ∏ s : GadgetMemberSlot m, slotLogical (targetH && s.1 && s.2.1) (b (s,0)) (b (s,1)) := by
    simp only [bareRoutedMember,Function.comp_apply,show memberSwapEndpoint routeBit = E from rfl,
      Equiv.symm_apply_apply]
  simp only [hPlain] at h
  have hProd := indexedCipherColumn_product π (p ∘ E)
    (fun s : GadgetMemberSlot m => fun b : Fin 2 → Bool => slotLogical (targetH && s.1 && s.2.1) (b 0) (b 1))
    (a ∘ E)
  rw [hProd] at h
  simp only [indexedCipherColumn_pair,Function.comp_apply] at h
  rw [← h]
  have hDot : nativeGadgetMemberBasis π (fun e => (p e).z) ⬝ᵥ
      (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x)) =
      ∑ s : GadgetMemberSlot m, (ω (E (s,0)) + ω (E (s,1))) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    have he (e : GadgetMemberEndpoint m) :
        (∑ j : Fin (Block v), nativeGadgetMemberBasis π (fun e => (p e).z) (e,j) *
          (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x)) (e,j)) = ω e :=
      Equiv.sum_comp ((finProdFinEquiv : Positions v ≃ Fin (Block v)).symm.trans π)
        (fun j => (p e).z j * (a e + (p e).x) j)
    simp only [he]
    rw [← Equiv.sum_comp E ω, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  rw [wordGadgetMemberPad,hDot,sign_sum_slots]
  unfold gadgetMemberPhysicalAmplitudes
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  rw [slot_pair_chart,memberNativePair_at]
  cases targetH && s.1 && s.2.1 <;> simp [E, ω]

end QSampVerif.Distillation
