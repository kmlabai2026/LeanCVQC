import Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeDensity
import Theorems.Lem_QSampVerif_CCZNativeOriginalChronologicalWeights

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev NodeRounds := cczDistillationNodeRounds

/-- A visible Section 10 cell contains the literal native reply word at
its absolute clock, the selected members, the three original Pauli
  histories, the two retired ciphertext coordinates, and the basis label
  used to contract the unused original resource packets. -/
abbrev OriginalCCZVisibleCell (v : ℕ) (P : Prover) (start k : ℕ) :=
  Path P (start+k*NodeRounds) NodeRounds ×
  (Fin 14 → Fin 3 → Bool) ×
  FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10) ×
  (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) ×
  OriginalDecoderPauliTape v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v ×
  (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v)

noncomputable instance (v : ℕ) (P : Prover) (start k : ℕ) : Fintype (OriginalCCZVisibleCell v P start k) := by
  exact @instFintypeProd _ _ (inferInstanceAs (Fintype (Path P (start+k*NodeRounds) NodeRounds)))
    (inferInstanceAs (Fintype ((Fin 14 → Fin 3 → Bool) ×
      FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10) ×
      (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) ×
      OriginalDecoderPauliTape v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v ×
      (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v))))

/-- The physical reply lengths at different node clocks can differ. The
finite history retains the correct type at each absolute clock. -/
abbrev OriginalCCZVisiblePrefix (A : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | k+1 => OriginalCCZVisiblePrefix A k × A k

instance (A : ℕ → Type) [∀ k, Fintype (A k)] (k : ℕ) : Fintype (OriginalCCZVisiblePrefix A k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih => exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (A k)))

private abbrev Visible (A : ℕ → Type) := OriginalCCZVisiblePrefix A

section

variable {A : ℕ → Type} {H : (k : ℕ) → Visible A k → Type*} {Code O : Type*}
variable [∀ k, Fintype (A k)] [∀ k p, Fintype (H k p)]

/-- Compose the positive original inner scalars on each actual visible
prefix. Its hidden index may depend on the selected packets of that prefix. -/
noncomputable def originalCCZDependentWeight
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ) :
    (k : ℕ) → (p : Visible A k) → Code → H k p → ℝ
  | 0, (), c, h => initial c h
  | k+1, (p,a), c, b => ∑ h, originalCCZDependentWeight initial refineAt k p c h * refineAt k p a c h b

omit [∀ k, Fintype (A k)] in
/-- The complete hidden trajectory remains a subprobability at every
fixed physical ciphertext prefix and original code. -/
theorem originalCCZDependentWeight_subprobability
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ)
    (init_nonneg : ∀ c a, 0 ≤ initial c a) (hInit : ∀ c, ∑ a, initial c a ≤ 1)
    (step_nonneg : ∀ k p a c h b, 0 ≤ refineAt k p a c h b)
    (hStep : ∀ k p a c h, ∑ b, refineAt k p a c h b ≤ 1) :
    let W := originalCCZDependentWeight initial refineAt
    ∀ k p c, (∀ h, 0 ≤ W k p c h) ∧ ∑ h, W k p c h ≤ 1 := by
  intro W k
  induction k with
  | zero => rintro ⟨⟩ c; exact ⟨init_nonneg c,hInit c⟩
  | succ k ih =>
    rintro ⟨p,a⟩ c
    obtain ⟨hn,ht⟩ := ih p c
    refine ⟨fun b => Finset.sum_nonneg (?_ : ∀ h ∈ Finset.univ, 0 ≤ W k p c h * refineAt k p a c h b),?_⟩
    · exact fun h _ => mul_nonneg (hn h) (step_nonneg k p a c h b)
    · change (∑ b, ∑ h, W k p c h * refineAt k p a c h b) ≤ 1
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun h _ => ?_).trans ht
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hStep k p a c h) (hn h)).trans_eq (mul_one _)

/-- Telescope the exact admitted original physical node readout. The
stopped high terms retain the original chosen suffix and the terminal
term retains the original recovered live key. -/
theorem originalCCZDependentReadout_decompose
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ)
    (read high : (k : ℕ) → (p : Visible A k) → Code → H k p → O → ℝ) (steps : ℕ) (c : Code)
    (hReplay : ∀ k < steps, ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A k, ∑ b : H (k+1) (p,a), refineAt k p a c h b * read (k+1) (p,a) c b o) (o : O) :
    let W := originalCCZDependentWeight initial refineAt
    (∑ h, initial c h * read 0 () c h o) =
      (∑ k ∈ Finset.range steps, ∑ p : Visible A k, ∑ h, W k p c h * high k p c h o) +
        ∑ p : Visible A steps, ∑ h, W steps p c h * read steps p c h o := by
  intro W
  induction steps with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,Fintype.sum_unique (fun p : Visible A 0 => ∑ h, W 0 p c h * read 0 p c h o)]
    rfl
  | succ k ih =>
    rw [ih (fun j hj => hReplay j (Nat.lt_succ_of_lt hj)),Finset.sum_range_succ,add_assoc]
    apply congrArg (_ + ·)
    have hCell (p : Visible A k) :
        (∑ h, W k p c h * read k p c h o) = (∑ h, W k p c h * high k p c h o) +
          ∑ a : A k, ∑ b : H (k+1) (p,a), W (k+1) (p,a) c b * read (k+1) (p,a) c b o := by
      simp only [hReplay k (Nat.lt_succ_self k),mul_add,Finset.sum_add_distrib]
      apply congrArg (_ + ·)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      change (∑ h, W k p c h * (refineAt k p a c h b * read (k+1) (p,a) c b o)) =
        (∑ h, W k p c h * refineAt k p a c h b) * read (k+1) (p,a) c b o
      simp only [Finset.sum_mul,mul_assoc]
    simp_rw [hCell]
    rw [Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Fintype.sum_prod_type (fun p : Visible A k × A k => ∑ h, W (k+1) p c h * read (k+1) p c h o)).symm

end

end QSampVerif.TriorthogonalCCZ
