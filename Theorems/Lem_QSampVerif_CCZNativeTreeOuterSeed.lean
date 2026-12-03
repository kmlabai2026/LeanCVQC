import Theorems.Lem_QSampVerif_CCZNativeTreeInputFactor
import Theorems.Lem_QSampVerif_GadgetIndexedEncoding

set_option autoImplicit false
set_option maxRecDepth 5750
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

/-- The actual auxiliary roster for one outer row supplies |+⟩ at the
first five slots and |0⟩ at the final nine slots. -/
noncomputable def outerResourceSeed (i : Fin 14) (b : Bool) : ℂ :=
  if i.val < 5 then QAlgorithms.hadamard b false else if b then 0 else 1

private theorem outerResourceRow_factor (b : Fin 14 → Bool) :
    (∏ i, outerResourceSeed i (b i)) =
      if decoderZeros (fun i => packetBit (b i)) = 0 then (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 else 0 := by
  let e : Fin 5 ⊕ Fin 9 ≃ Fin 14 := finSumFinEquiv
  rw [← Equiv.prod_comp e (fun i => outerResourceSeed i (b i)),Fintype.prod_sum_type]
  have hPlus (i : Fin 5) :
      outerResourceSeed (e (.inl i)) (b (e (.inl i))) = (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hi : (e (.inl i)).val < 5 := i.isLt
    unfold outerResourceSeed
    rw [if_pos hi]
    cases b (e (.inl i)) <;> simp [QAlgorithms.hadamard]
  have hZero (i : Fin 9) :
      outerResourceSeed (e (.inr i)) (b (e (.inr i))) = if b (Fin.natAdd 5 i) then 0 else 1 := by
    have hi : ¬ (e (.inr i)).val < 5 := by change ¬ 5+i.val < 5; omega
    unfold outerResourceSeed
    rw [if_neg hi]
    rfl
  simp only [hPlus,hZero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  by_cases h : decoderZeros (fun i => packetBit (b i)) = 0
  · rw [if_pos h]
    have hz (i : Fin 9) : b (Fin.natAdd 5 i) = false := by
      have hh := congrFun h i
      change packetBit (b (Fin.natAdd 5 i)) = 0 at hh
      cases he : b (Fin.natAdd 5 i) <;> simp [packetBit,he] at hh ⊢
    simp [hz]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i : Fin 9, b (Fin.natAdd 5 i) = true := by
      by_contra he
      apply h
      funext i
      change packetBit (b (Fin.natAdd 5 i)) = 0
      cases hb : b (Fin.natAdd 5 i)
      · rfl
      · exact (he ⟨i,hb⟩).elim
    have hp : (∏ i : Fin 9, if b (Fin.natAdd 5 i) then (0 : ℂ) else 1) = 0 :=
      Finset.prod_eq_zero (i:=i) (Finset.mem_univ _) (by simp [hi])
    rw [hp,mul_zero]

/-- The logical input to the three outer encoders is precisely the
independently produced zero/plus tensor in the actual job order. -/
theorem initializeThreeOuterBlocks_product (a : Qubits 42) :
    initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) () =
      ∏ j : Fin 42, outerResourceSeed ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).2 (a j) := by
  let e : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  rw [← Equiv.prod_comp e (fun j => outerResourceSeed (e.symm j).2 (a j)),Fintype.prod_prod_type]
  simp only [Equiv.symm_apply_apply,outerResourceRow_factor,Fin.prod_univ_three]
  let u (r : Fin 3) := decoderZeros (fun i => packetBit (a (e (r,i))))
  change (if (u 0,u 1,u 2) = 0 then (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^15 * 1 else 0) =
    (if u 0 = 0 then (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 else 0) *
    (if u 1 = 0 then (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 else 0) *
    (if u 2 = 0 then (↑((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 else 0)
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> by_cases h2 : u 2 = 0 <;>
    simp [h0,h1,h2]
  simp only [← inv_pow,← pow_add]

/-- The authenticated outer seed is the same tensor in physical packet
coordinates, with the actual separate key for each selected bank. -/
theorem initializeThreeOuterBlocks_cipher_product {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (a : RegisterBasis v 42) :
    encodeRegister v 42 π keys (fun y (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis y) ()) a () =
      ∏ j : Fin 42, encrypt π (keys j)
        (encodeWithTraps v (fun b (_ : Unit) => outerResourceSeed ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).2 b))
        (a j) () := by
  unfold encodeRegister
  simp only [initializeThreeOuterBlocks_product,← Finset.prod_mul_distrib]
  let cell (j : Fin 42) (b : Bool) :=
    cipherBasis v π (keys j) b (a j) * outerResourceSeed ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).2 b
  change (∑ s : Fin 42 → Bool, ∏ j, cell j (s j)) = _
  rw [← Fintype.prod_sum cell]
  apply Finset.prod_congr rfl
  intro j _
  exact cipherBasis_sum v π (keys j) (a j) (outerResourceSeed ((finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j).2)

end QSampVerif.TriorthogonalCCZ
