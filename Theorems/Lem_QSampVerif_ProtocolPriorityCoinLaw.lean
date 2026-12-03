import Theorems.Lem_QSampVerif_PriorityShuffleTape
import Theorems.Lem_QSampVerif_FiniteDyadicRounding

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity FiniteDyadicRounding
open scoped Classical

noncomputable section

private def priorityCoinFiber {A B : Type*} [Fintype A] (emit : A → B) (b : B) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, if emit a = b then 1 else 0

private theorem priorityCoinFiber_eq_card {A B : Type*} [Fintype A] (emit : A → B) (b : B) :
    priorityCoinFiber emit b = (Fintype.card {a // emit a = b} : ℝ) / Fintype.card A := by
  unfold priorityCoinFiber
  rw [Fintype.card_subtype]
  simp only [Finset.card_filter,div_eq_mul_inv,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [mul_comm]

private theorem uniform_map_expectation {A B : Type*} [Fintype A] [Fintype B]
    (emit : A → B) (test : B → ℝ) :
    (∑ b, priorityCoinFiber emit b * test b) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a, test (emit a) := by
  simp only [priorityCoinFiber,mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem uniform_dependent_map_expectation {n : ℕ} (A B : Fin n → Type*)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (emit : ∀ i, A i → B i) (test : (∀ i, B i) → ℝ) :
    (Fintype.card (∀ i, A i) : ℝ)⁻¹ * (∑ a : ∀ i, A i, test (fun i => emit i (a i))) =
      ∑ b : ∀ i, B i, (∏ i, priorityCoinFiber (emit i) (b i)) * test b := by
  let f (a : ∀ i, A i) (i : Fin n) := emit i (a i)
  rw [← uniform_map_expectation f test]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp only [priorityCoinFiber,Fintype.card_pi,Nat.cast_prod,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  congr 1
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : f a = b
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one fun i _ => if_pos (congrFun h i)
  · rw [if_neg h]
    have hf : ∃ i, emit i (a i) ≠ b i := by
      by_contra he
      push Not at he
      exact h (funext he)
    obtain ⟨i,hi⟩ := hf
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- The permutation read from one literal finite priority word. -/
def decodePriorityCoin (n bits : ℕ) (seed : Qubits (n*(2*n+bits))) : Equiv.Perm (Fin n) :=
  priorityOrder (priorityTapeEquiv n (2*n+bits) seed)

private theorem priorityRankEmbedding_fits (n bits : ℕ) : n ≤ 2^(2*n+bits) := by
  have h : n ≤ 2^n := by simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow n 1
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Use distinct priorities equal to the desired ranks. This puts an
exact permutation back into the original fixed-width private tape. -/
def encodePriorityCoin (n bits : ℕ) (π : Equiv.Perm (Fin n)) : Qubits (n*(2*n+bits)) :=
  (priorityTapeEquiv n (2*n+bits)).symm (Fin.castLE (priorityRankEmbedding_fits n bits) ∘ π)

@[simp] theorem decodePriorityCoin_encode (n bits : ℕ) (π : Equiv.Perm (Fin n)) :
    decodePriorityCoin n bits (encodePriorityCoin n bits π) = π := by
  let e : Fin n ↪ Fin (2^(2*n+bits)) := Fin.castLEEmb (priorityRankEmbedding_fits n bits)
  have hOrder : priorityOrder (e : Fin n → Fin (2^(2*n+bits))) = Equiv.refl (Fin n) := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [priorityOrder_val]
    unfold priorityRank
    have hPred (j : Fin n) : priorityBefore e j i ↔ j.val < i.val := by
      unfold priorityBefore
      constructor
      · rintro (h | ⟨h,hlt⟩)
        · exact h
        · exact ((ne_of_lt hlt) (e.injective h)).elim
      · exact Or.inl
    simp only [hPred]
    rw [← Fintype.card_subtype]
    let q : {j : Fin n // j.val < i.val} ≃ Fin i.val := {
      toFun := fun j => ⟨j.val.val,j.property⟩
      invFun := fun j => ⟨Fin.castLE i.isLt.le j,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    rw [Fintype.card_congr q,Fintype.card_fin]
    rfl
  unfold decodePriorityCoin encodePriorityCoin
  rw [Equiv.apply_symm_apply]
  change priorityOrder (e ∘ π) = π
  rw [priorityOrder_precomp e.injective,hOrder,Equiv.trans_refl]

private def priorityCoinLaw (n bits : ℕ) (π : Equiv.Perm (Fin n)) : ℝ :=
  priorityCoinFiber (decodePriorityCoin n bits) π

private def uniformPriorityCoin (n : ℕ) (_ : Equiv.Perm (Fin n)) : ℝ := (n.factorial : ℝ)⁻¹

private theorem priorityCoinLaw_sum (n bits : ℕ) : (∑ π, priorityCoinLaw n bits π) = 1 := by
  have h := uniform_map_expectation (decodePriorityCoin n bits) (fun _ => (1 : ℝ))
  have hCard : (Fintype.card (Qubits (n*(2*n+bits))) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Qubits (n*(2*n+bits))) ≠ 0)
  simpa only [priorityCoinLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hCard] using h

private theorem uniformPriorityCoin_sum (n : ℕ) : (∑ π, uniformPriorityCoin n π) = 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  simp only [uniformPriorityCoin,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_inv_cancel₀ hn]

/-- Round every private priority table at once. The test may use the whole
array jointly, so it may include the acceptance of a later adaptive
interaction with an arbitrary prover. -/
theorem priorityCoinArray_expectation_le (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : ((i : Fin k) → Equiv.Perm (Fin (size i))) → ℝ)
    (hLower : ∀ π, 0 ≤ test π) (hUpper : ∀ π, test π ≤ 1) :
    let Seeds := (i : Fin k) → Qubits (size i*(2*size i+bits))
    let Perms := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card Seeds : ℝ)⁻¹ * (∑ seed : Seeds, test (fun i => decodePriorityCoin (size i) bits (seed i))) -
      (Fintype.card Perms : ℝ)⁻¹ * (∑ π : Perms, test π)| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Seeds Perms
  let μ (i : Fin k) := priorityCoinLaw (size i) bits
  let ν (i : Fin k) := uniformPriorityCoin (size i)
  have hReal := uniform_dependent_map_expectation (fun i : Fin k => Qubits (size i*(2*size i+bits)))
    (fun i => Equiv.Perm (Fin (size i))) (fun i => decodePriorityCoin (size i) bits) test
  change (Fintype.card Seeds : ℝ)⁻¹*(∑ seed : Seeds, test (fun i => decodePriorityCoin (size i) bits (seed i))) =
    ∑ π : Perms, (∏ i, μ i (π i))*test π at hReal
  have hIdeal : (Fintype.card Perms : ℝ)⁻¹*(∑ π : Perms, test π) = ∑ π : Perms, (∏ i, ν i (π i))*test π := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    change (Fintype.card ((i : Fin k) → Equiv.Perm (Fin (size i))) : ℝ)⁻¹ = ∏ i, ((size i).factorial : ℝ)⁻¹
    rw [Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib]
    simp only [Fintype.card_perm,Fintype.card_fin]
  rw [hReal,hIdeal]
  have hμ : ∀ i a, 0 ≤ μ i a := fun _ _ => by unfold μ priorityCoinLaw priorityCoinFiber; positivity
  have hν : ∀ i a, 0 ≤ ν i a := fun _ _ => by unfold ν uniformPriorityCoin; positivity
  have hNorm : ∀ (ρ : (i : Fin k) → Equiv.Perm (Fin (size i)) → ℝ),
      (∀ i, ∑ a, ρ i a = 1) → (∑ π : Perms, ∏ i, ρ i (π i)) = 1 := by
    intro ρ hρ
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hρ i
  refine (expectation_error_le _ _ test (hNorm μ (fun i => priorityCoinLaw_sum (size i) bits))
    (hNorm ν (fun i => uniformPriorityCoin_sum (size i))) hLower hUpper).trans ?_
  refine (finiteTvDist_dependentProduct_le k _ μ ν hμ hν (fun i => priorityCoinLaw_sum (size i) bits)
    (fun i => uniformPriorityCoin_sum (size i))).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, ((2 : ℝ)^bits)⁻¹ := by
      apply Finset.sum_le_sum
      intro i _
      have h := (priorityShuffleFromTape_tv_le (size i) (2*size i+bits)).trans (priorityTapeWidth_error (size i) bits)
      let emit := decodePriorityCoin (size i) bits
      let τ (π : Equiv.Perm (Fin (size i))) := @Fintype.card {a // emit a = π}
        (@Subtype.fintype _ _ (fun a => Fintype.decidableEqEquivFintype (emit a) π) _)
      have hLaw : priorityCoinLaw (size i) bits = fun π => (τ π : ℝ)/Fintype.card (Qubits (size i*(2*size i+bits))) := by
        funext π
        change priorityCoinFiber emit π = _
        rw [priorityCoinFiber_eq_card]
        congr 1
        let f₀ : Fintype {a // emit a = π} := @Subtype.fintype _ _ (fun a => Classical.propDecidable (emit a = π)) _
        let f₁ : Fintype {a // emit a = π} := @Subtype.fintype _ _ (fun a => Fintype.decidableEqEquivFintype (emit a) π) _
        exact congrArg (fun n : ℕ => (n : ℝ)) (@Fintype.card_congr _ _ f₀ f₁ (Equiv.refl _))
      change finiteTvDist (priorityCoinLaw (size i) bits) (fun _ => ((size i).factorial : ℝ)⁻¹) ≤ _
      rw [hLaw]
      simpa only [τ,emit,decodePriorityCoin,one_div] using h
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Uniform independent coins that are already sampled exactly can be
used together with the rounded priority arrays at the same error cost. -/
theorem priorityCoinArray_withPrivateCoins_le {E : Type*} [Fintype E] [Nonempty E]
    (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : E → ((i : Fin k) → Equiv.Perm (Fin (size i))) → ℝ)
    (hLower : ∀ e π, 0 ≤ test e π) (hUpper : ∀ e π, test e π ≤ 1) :
    let Seeds := (i : Fin k) → Qubits (size i*(2*size i+bits))
    let Perms := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card (E × Seeds) : ℝ)⁻¹ * (∑ z : E × Seeds, test z.1 (fun i => decodePriorityCoin (size i) bits (z.2 i))) -
      (Fintype.card (E × Perms) : ℝ)⁻¹ * (∑ z : E × Perms, test z.1 z.2)| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Seeds Perms
  let p (e : E) := (Fintype.card Seeds : ℝ)⁻¹ * ∑ seed : Seeds, test e (fun i => decodePriorityCoin (size i) bits (seed i))
  let q (e : E) := (Fintype.card Perms : ℝ)⁻¹ * ∑ π : Perms, test e π
  let w := (Fintype.card E : ℝ)⁻¹
  have hAverage {X : Type} [Fintype X] (f : E → X → ℝ) :
      (Fintype.card (E × X) : ℝ)⁻¹*(∑ z : E × X, f z.1 z.2) =
        w*∑ e, (Fintype.card X : ℝ)⁻¹*∑ t, f e t := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type,← Finset.mul_sum]
    unfold w
    ring
  rw [hAverage (fun e (seed : Seeds) => test e (fun i => decodePriorityCoin (size i) bits (seed i))),
    hAverage (fun e (π : Perms) => test e π)]
  change |w*(∑ e, p e)-w*(∑ e, q e)| ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ w)]
  calc
    _ ≤ w*∑ e, |p e-q e| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ w*∑ _ : E, (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by positivity)
      exact priorityCoinArray_expectation_le k size bits (test e) (hLower e) (hUpper e)
    _ = _ := by
      have hE : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card E ≠ 0)
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,w,inv_mul_cancel_left₀ hE]

end

end QSampVerif
