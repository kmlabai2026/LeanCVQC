import Theorems.Lem_QSampVerif_ProtocolPriorityCoinLaw

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

noncomputable section

/-- Keep the original distinct priority values and assign them the desired
ranks. On a collision use the canonical representative of those ranks. -/
def priorityTapeExactRanks (n bits : ℕ) (seed : Qubits (n*(2*n+bits))) (π : Equiv.Perm (Fin n)) :
    Qubits (n*(2*n+bits)) :=
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  if Function.Injective a then e.symm (a ∘ (π.trans (priorityOrder a).symm)) else encodePriorityCoin n bits π

@[simp] theorem decodePriorityCoin_exactRanks (n bits : ℕ) (seed : Qubits (n*(2*n+bits)))
    (π : Equiv.Perm (Fin n)) : decodePriorityCoin n bits (priorityTapeExactRanks n bits seed π) = π := by
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  by_cases h : Function.Injective a
  · have hTape : priorityTapeExactRanks n bits seed π = e.symm (a ∘ (π.trans (priorityOrder a).symm)) := by
      exact if_pos h
    rw [hTape]
    change priorityOrder (e (e.symm (a ∘ (π.trans (priorityOrder a).symm)))) = _
    rw [Equiv.apply_symm_apply,priorityOrder_precomp h,Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.trans_refl]
  · have hTape : priorityTapeExactRanks n bits seed π = encodePriorityCoin n bits π := if_neg h
    rw [hTape,decodePriorityCoin_encode]

private def reorderPriorityTape (n bits : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Qubits (n*(2*n+bits))) :=
  let e := priorityTapeEquiv n (2*n+bits)
  (e.trans (Equiv.arrowCongr σ.symm (Equiv.refl _))).trans e.symm

private theorem priorityTapeExactRanks_eq_reordered (n bits : ℕ) (seed : Qubits (n*(2*n+bits)))
    (σ : Equiv.Perm (Fin n)) (h : Function.Injective (priorityTapeEquiv n (2*n+bits) seed)) :
    priorityTapeExactRanks n bits seed (σ.trans (decodePriorityCoin n bits seed)) = reorderPriorityTape n bits σ seed := by
  let e := priorityTapeEquiv n (2*n+bits)
  let a := e seed
  have hTape : priorityTapeExactRanks n bits seed (σ.trans (decodePriorityCoin n bits seed)) =
      e.symm (a ∘ ((σ.trans (priorityOrder a)).trans (priorityOrder a).symm)) := if_pos h
  rw [hTape,Equiv.trans_assoc,Equiv.self_trans_symm,Equiv.trans_refl]
  rfl

private theorem uniformTapeCoupling {Tape Perm : Type*} [Fintype Tape] [Fintype Perm] [Nonempty Perm]
    (test : Tape → ℝ) (bad : Tape → ℝ) (replace : Tape → Perm → Tape)
    (reorder : Perm → Equiv.Perm Tape) (shift : Tape → Equiv.Perm Perm)
    (hError : ∀ w σ, |test (reorder σ w)-test (replace w (shift w σ))| ≤ bad w) :
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w, test w) - (Fintype.card Tape : ℝ)⁻¹ *
      ∑ w, (Fintype.card Perm : ℝ)⁻¹ * ∑ π, test (replace w π)| ≤ (Fintype.card Tape : ℝ)⁻¹ * ∑ w, bad w := by
  let α := (Fintype.card Tape : ℝ)⁻¹
  let β := (Fintype.card Perm : ℝ)⁻¹
  let X (w : Tape) (σ : Perm) := test (reorder σ w)
  let Y (w : Tape) (σ : Perm) := test (replace w (shift w σ))
  have hα : 0 ≤ α := by unfold α; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have hβNorm : β * (Fintype.card Perm : ℝ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Perm ≠ 0))
  have hX (σ : Perm) : (∑ w, X w σ) = ∑ w : Tape, test w := Equiv.sum_comp (reorder σ) test
  have hActual : (∑ w : Tape, test w) = ∑ w, β * ∑ σ : Perm, X w σ := by
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp only [hX,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hβNorm,one_mul]
  have hExact (w : Tape) : (∑ σ : Perm, Y w σ) = ∑ π : Perm, test (replace w π) :=
    Equiv.sum_comp (shift w) (fun π => test (replace w π))
  have hAverage (w : Tape) : |β * (∑ σ, X w σ) - β * ∑ σ, Y w σ| ≤ bad w := by
    rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hβ]
    calc
      _ ≤ β * ∑ σ, |X w σ-Y w σ| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hβ
      _ ≤ β * ∑ _ : Perm, bad w := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ _ => hError w σ)) hβ
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hβNorm,one_mul]
  change |α * (∑ w : Tape, test w) - α * ∑ w : Tape, β * ∑ π : Perm, test (replace w π)| ≤ _
  rw [hActual,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg hα]
  simp only [← hExact]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hα).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hAverage w) hα)

private def shiftPriorityPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  ⟨(·.trans τ),(·.trans τ.symm),by intro σ; simp [Equiv.trans_assoc],by intro π; simp [Equiv.trans_assoc]⟩

private def priorityTapeCollisionFlag (n bits : ℕ) (w : Qubits (n*(2*n+bits))) : ℝ :=
  if ¬Function.Injective (priorityTapeEquiv n (2*n+bits) w) then 1 else 0

private theorem priorityTapeCollisionFlag_nonneg (n bits : ℕ) (w : Qubits (n*(2*n+bits))) :
    0 ≤ priorityTapeCollisionFlag n bits w := by unfold priorityTapeCollisionFlag; positivity

private theorem priorityTapeCollisionFlag_average_le (n bits : ℕ) :
    (Fintype.card (Qubits (n*(2*n+bits))) : ℝ)⁻¹ * ∑ w, priorityTapeCollisionFlag n bits w ≤ ((2 : ℝ)^bits)⁻¹ := by
  let e := priorityTapeEquiv n (2*n+bits)
  have hCollision : (Fintype.card (Qubits (n*(2*n+bits))) : ℝ)⁻¹ * ∑ w, priorityTapeCollisionFlag n bits w =
      priorityCollision (Fin (2^(2*n+bits))) n := by
    rw [show (∑ w, priorityTapeCollisionFlag n bits w) =
      ∑ a : Fin n → Fin (2^(2*n+bits)), if ¬Function.Injective a then (1 : ℝ) else 0 from
      Equiv.sum_comp e (fun a : Fin n → Fin (2^(2*n+bits)) => if ¬Function.Injective a then (1 : ℝ) else 0)]
    unfold priorityCollision
    rw [Fintype.card_congr e]
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_comm,one_mul]
  rw [hCollision]
  refine (priorityCollision_le (α := Fin (2^(2*n+bits))) (n := n)).trans ?_
  simpa only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using priorityTapeWidth_error n bits

private theorem uniformTapeProduct_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (test : A → ℝ) :
    (Fintype.card (A × B) : ℝ)⁻¹ * (∑ w : A × B, test w.1) = (Fintype.card A : ℝ)⁻¹ * ∑ w : A, test w := by
  have hB : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,mul_inv_rev]
  calc
    _ = (Fintype.card A : ℝ)⁻¹ * ((Fintype.card B : ℝ)⁻¹ * (Fintype.card B : ℝ)) * ∑ w : A, test w := by ring
    _ = _ := by rw [inv_mul_cancel₀ hB,mul_one]


/-- Replace the literal tape ranks by an independent uniform permutation.
For a bounded experiment on the entire original word, the only error is
the chance of a priority collision. No assumption about the experiment's
dependence on unused priority bits is needed. -/
theorem priorityTapeExactRanks_expectation_le (n bits : ℕ)
    (test : Qubits (n*(2*n+bits)) → ℝ) (hLower : ∀ w, 0 ≤ test w) (hUpper : ∀ w, test w ≤ 1) :
    let Tape := Qubits (n*(2*n+bits))
    let Perm := Equiv.Perm (Fin n)
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) -
      (Fintype.card Tape : ℝ)⁻¹ * ∑ w : Tape, (Fintype.card Perm : ℝ)⁻¹ *
        ∑ π : Perm, test (priorityTapeExactRanks n bits w π)| ≤ ((2 : ℝ)^bits)⁻¹ := by
  intro Tape Perm
  refine (uniformTapeCoupling test (priorityTapeCollisionFlag n bits) (priorityTapeExactRanks n bits)
    (reorderPriorityTape n bits) (fun w => shiftPriorityPerm (decodePriorityCoin n bits w)) ?_).trans
    (priorityTapeCollisionFlag_average_le n bits)
  intro w σ
  by_cases h : Function.Injective (priorityTapeEquiv n (2*n+bits) w)
  · rw [show priorityTapeExactRanks n bits w (shiftPriorityPerm (decodePriorityCoin n bits w) σ) =
      reorderPriorityTape n bits σ w from priorityTapeExactRanks_eq_reordered n bits w σ h,sub_self,abs_zero]
    exact priorityTapeCollisionFlag_nonneg n bits w
  · rw [show priorityTapeCollisionFlag n bits w = 1 from if_pos h,abs_le]
    have hx₀ := hLower (reorderPriorityTape n bits σ w)
    have hx₁ := hUpper (reorderPriorityTape n bits σ w)
    have hy₀ := hLower (priorityTapeExactRanks n bits w (shiftPriorityPerm (decodePriorityCoin n bits w) σ))
    have hy₁ := hUpper (priorityTapeExactRanks n bits w (shiftPriorityPerm (decodePriorityCoin n bits w) σ))
    exact ⟨by linarith only [hx₀,hy₁],by linarith only [hx₁,hy₀]⟩

/-- Independently assign exact uniform ranks to every priority word while
retaining the entire original private tape as input to the test. -/
theorem priorityTapeArrayExactRanks_expectation_le {E : Type*} [Fintype E] [Nonempty E]
    (k : ℕ) (size : Fin k → ℕ) (bits : ℕ)
    (test : E × ((i : Fin k) → Qubits (size i*(2*size i+bits))) → ℝ)
    (hLower : ∀ w, 0 ≤ test w) (hUpper : ∀ w, test w ≤ 1) :
    let Tape := E × ((i : Fin k) → Qubits (size i*(2*size i+bits)))
    let Perm := (i : Fin k) → Equiv.Perm (Fin (size i))
    |(Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, test w) - (Fintype.card Tape : ℝ)⁻¹ *
      ∑ w : Tape, (Fintype.card Perm : ℝ)⁻¹ * ∑ π : Perm,
        test (w.1,fun i => priorityTapeExactRanks (size i) bits (w.2 i) (π i))| ≤ (k : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro Tape Perm
  let Width (i : Fin k) := Qubits (size i*(2*size i+bits))
  let replace (w : Tape) (π : Perm) : Tape := (w.1,fun i => priorityTapeExactRanks (size i) bits (w.2 i) (π i))
  let reorder (σ : Perm) : Equiv.Perm Tape := (Equiv.refl E).prodCongr
    (Equiv.piCongrRight fun i => reorderPriorityTape (size i) bits (σ i))
  let shift (w : Tape) : Equiv.Perm Perm := Equiv.piCongrRight fun i => shiftPriorityPerm (decodePriorityCoin (size i) bits (w.2 i))
  let flag (w : Tape) (i : Fin k) := priorityTapeCollisionFlag (size i) bits (w.2 i)
  let bad (w : Tape) := ∑ i, flag w i
  have hError (w : Tape) (σ : Perm) : |test (reorder σ w)-test (replace w (shift w σ))| ≤ bad w := by
    by_cases h : ∀ i, Function.Injective (priorityTapeEquiv (size i) (2*size i+bits) (w.2 i))
    · have hw : replace w (shift w σ) = reorder σ w := by
        apply Prod.ext
        · rfl
        · funext i
          exact priorityTapeExactRanks_eq_reordered (size i) bits (w.2 i) (σ i) (h i)
      rw [hw,sub_self,abs_zero]
      exact Finset.sum_nonneg fun i _ => priorityTapeCollisionFlag_nonneg (size i) bits (w.2 i)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hOne : 1 ≤ bad w := by
        have hf : flag w i = 1 := if_pos hi
        rw [← hf]
        exact Finset.single_le_sum (f := flag w) (fun j _ => priorityTapeCollisionFlag_nonneg (size j) bits (w.2 j)) (Finset.mem_univ i)
      refine (abs_le.mpr ⟨?_,?_⟩).trans hOne
      · linarith only [hLower (reorder σ w),hUpper (replace w (shift w σ))]
      · linarith only [hUpper (reorder σ w),hLower (replace w (shift w σ))]
  refine (uniformTapeCoupling test bad replace reorder shift hError).trans ?_
  have hMarginal (i : Fin k) :
      (Fintype.card Tape : ℝ)⁻¹ * ∑ w, flag w i ≤ ((2 : ℝ)^bits)⁻¹ := by
    let Other := E × ((j : {j : Fin k // j ≠ i}) → Width j)
    let e : Tape ≃ Width i × Other :=
      ((Equiv.refl E).prodCongr (Equiv.piSplitAt i Width)).trans
        ⟨fun (a,b,c) => (b,a,c),fun (b,a,c) => (a,b,c),fun _ => rfl,fun _ => rfl⟩
    have hSum : (∑ w : Tape, priorityTapeCollisionFlag (size i) bits (w.2 i)) =
        ∑ z : Width i × Other, priorityTapeCollisionFlag (size i) bits z.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    change (Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, priorityTapeCollisionFlag (size i) bits (w.2 i)) ≤ _
    rw [Fintype.card_congr e,hSum]
    rw [uniformTapeProduct_fst]
    exact priorityTapeCollisionFlag_average_le (size i) bits
  change (Fintype.card Tape : ℝ)⁻¹ * (∑ w : Tape, ∑ i, flag w i) ≤ _
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin k, ((2 : ℝ)^bits)⁻¹ := Finset.sum_le_sum fun i _ => hMarginal i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end

end QSampVerif
