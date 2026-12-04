import Theorems.Lem_QSampVerif_TagEdge
import Solutions.Sol_QSampVerif_lemma_3_16

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Kronecker

private theorem kronecker_le_of_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {A B : Matrix α α ℂ} {C D : Matrix β β ℂ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hC : 0 ≤ C) (hCD : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have hEq : B ⊗ₖ D - A ⊗ₖ C = (B - A) ⊗ₖ D + A ⊗ₖ (D - C) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  apply Matrix.le_iff.mpr
  rw [hEq]
  exact ((Matrix.le_iff.mp hAB).kronecker (Matrix.nonneg_iff_posSemidef.mp (hC.trans hCD))).add
    ((Matrix.nonneg_iff_posSemidef.mp hA).kronecker (Matrix.le_iff.mp hCD))

/-- The orientation-dependent attenuation for one checked edge. -/
noncomputable def tagEdgeFactor (b c : Bool) : ℝ := if b = c then 1 else 24 / 25

/-- Computational basis for a list of disjoint checked tag pairs. -/
abbrev TagPairs : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Bool) × TagPairs n

instance (n : ℕ) : Fintype (TagPairs n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Bool) × TagPairs n))

noncomputable def tagTensor : (n : ℕ) →
    (Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) → Matrix (TagPairs n) (TagPairs n) ℂ
  | 0, _ => (1 : Matrix Unit Unit ℂ)
  | n + 1, R => R 0 ⊗ₖ tagTensor n fun i => R i.succ

/-- The physical computational-basis assignment to the disjoint pairs. -/
def tagPairsCoordinates : (n : ℕ) → TagPairs n ≃ (Fin n → Bool × Bool)
  | 0 => ⟨fun _ i => Fin.elim0 i, fun _ => (), fun _ => Subsingleton.elim _ _,
      fun _ => funext fun i => Fin.elim0 i⟩
  | n + 1 => ((Equiv.refl (Bool × Bool)).prodCongr (tagPairsCoordinates n)).trans
      (Fin.consEquiv (fun _ : Fin (n + 1) => Bool × Bool))

theorem tagTensor_apply (n : ℕ) (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (u v : TagPairs n) : tagTensor n R u v =
      ∏ i, R i (tagPairsCoordinates n u i) (tagPairsCoordinates n v i) := by
  induction n with
  | zero => simp [tagTensor]
  | succ n ih =>
    rw [tagTensor, Matrix.kronecker_apply, Fin.prod_univ_succ, ih]
    simp [tagPairsCoordinates]

/-- Averaging over all private label arrays is the tensor of the independent edge averages. -/
theorem tagTensor_sum_independent {A : Type*} [Fintype A] (n : ℕ)
    (T : Fin n → A → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (∑ a : Fin n → A, tagTensor n (fun i => T i (a i))) = tagTensor n (fun i => ∑ a, T i a) := by
  classical
  ext x y
  simp only [Matrix.sum_apply, tagTensor_apply, Fintype.prod_sum]

theorem tagTensor_nonneg (n : ℕ) (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hR : ∀ i, 0 ≤ R i) : 0 ≤ tagTensor n R := by

  induction n with
  | zero => exact (Matrix.PosSemidef.one (R := ℂ) (n := Unit)).nonneg
  | succ n ih =>
    exact ((Matrix.nonneg_iff_posSemidef.mp (hR 0)).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (ih (fun i => R i.succ) fun i => hR i.succ))).nonneg

private theorem tagTensor_le (n : ℕ) (R S : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hR : ∀ i, 0 ≤ R i) (hRS : ∀ i, R i ≤ S i) : tagTensor n R ≤ tagTensor n S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact kronecker_le_of_nonneg (hR 0) (hRS 0)
      (tagTensor_nonneg n _ fun i => hR i.succ) (ih _ _ (fun i => hR i.succ) fun i => hRS i.succ)

private theorem tagTensor_smul (n : ℕ) (a : Fin n → ℝ)
    (R : Fin n → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    tagTensor n (fun i => (a i : ℂ) • R i) = (∏ i, a i) • tagTensor n R := by
  induction n with
  | zero => rw [Fin.prod_univ_zero, one_smul, tagTensor, tagTensor]
  | succ n ih =>
    rw [tagTensor, tagTensor, ih, Fin.prod_univ_succ]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

private noncomputable abbrev pairReference : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (1 / 4 : ℂ) • 1

/-- The averaged input across the checked edges with no selection on the private labels. -/
noncomputable def tagPairsReference (n : ℕ) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun _ => pairReference

/-- The input averaged over the labels that pass for one fixed history's reports and
orientations. Each edge contributes its distinct pair of private tags. -/
noncomputable def tagPairsAccepted (n : ℕ) (b c reportX reportZ : Fin n → Bool)
    (F G : Matrix Bool Bool ℂ) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun i => tagEdgeAverage (b i) (c i) (reportX i) (reportZ i) F G F G

/-- The one-edge bounds multiply across checked edges before any joint postprocessing. -/
theorem tagPairsAccepted_le (n : ℕ) (b c reportX reportZ : Fin n → Bool)
    (F G : Matrix Bool Bool ℂ) : tagPairsAccepted n b c reportX reportZ F G ≤
      (∏ i, tagEdgeFactor (b i) (c i)) • tagPairsReference n := by
  rw [tagPairsReference, ← tagTensor_smul]
  apply tagTensor_le
  · intro i
    exact tagEdgeAverage_nonneg _ _ _ _ _ _ _ _
  · intro i
    have h := tagEdgeAverage_le (b i) (c i) (reportX i) (reportZ i) F G F G
    by_cases hEq : b i = c i
    · simpa [tagEdgeFactor, hEq, pairReference] using h
    · simpa [tagEdgeFactor, hEq, pairReference, smul_smul, div_eq_mul_inv, mul_assoc] using h

/-- A positive linear test of the whole workspace preserves the product bound for the
selected history. The rest of the workspace may include previously retained quantum memory. -/
theorem tagPairs_history_bound {R : Type*} [Fintype R] (n : ℕ)
    (b c reportX reportZ : Fin n → Bool) (F G : Matrix Bool Bool ℂ)
    (ξ : Matrix R R ℂ) (hξ : 0 ≤ ξ)
    (test : Matrix (TagPairs n × R) (TagPairs n × R) ℂ →ₗ[ℝ] ℝ) (hTest : Monotone test) :
    test (tagPairsAccepted n b c reportX reportZ F G ⊗ₖ ξ) ≤
      (∏ i, tagEdgeFactor (b i) (c i)) * test (tagPairsReference n ⊗ₖ ξ) := by
  have hBound := kronecker_le_of_nonneg
    (tagTensor_nonneg n _ fun i => tagEdgeAverage_nonneg (b i) (c i) (reportX i) (reportZ i) F G F G)
    (tagPairsAccepted_le n b c reportX reportZ F G) hξ (le_refl ξ)
  simpa only [tagPairsAccepted, Matrix.smul_kronecker, map_smul, smul_eq_mul] using hTest hBound

/-- The attenuation is exactly a power of the number of disagreeing edges, counting each
distinct pair even if the underlying multigraph has parallel edges. -/
theorem tagEdgeFactor_prod (n : ℕ) (b c : Fin n → Bool) :
    (∏ i, tagEdgeFactor (b i) (c i)) =
      (24 / 25 : ℝ) ^ (Finset.univ.filter fun i => b i ≠ c i).card := by
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : b i = c i <;> simp [tagEdgeFactor, h]

/-- The size of the smaller orientation class outside the designated bad sites. -/
def tagMinority {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (s : V → Bool) : ℕ :=
  min (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card
    (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card

/-- The history sum in the relative tag bound. Each fixed history can use its own
reports, orientation labels, and postprocessing map. The event and nonnegative weight
may depend on the full history. -/
theorem weighted_tag_relative_bound {V X : Type*} [Fintype V] [DecidableEq V]
    (G : Multigraph V) (S : Finset V) (α t : ℝ) (hα : 0 ≤ α)
    (hG : G.HasEdgeExpansion α) (hDegree : ∀ v, G.degree v ≤ 8)
    (histories : Finset X) (s : X → V → Bool) (w accepted total : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : ∀ x, 0 ≤ total x)
    (hHistory : ∀ x, accepted x ≤ (24 / 25 : ℝ) ^ G.disagreements S (s x) * total x) :
    (∑ x ∈ histories.filter (fun x => t ≤ tagMinority S (s x)), w x * accepted x) ≤
      (24 / 25 : ℝ) ^ (α * t - 8 * S.card) * ∑ x ∈ histories, w x * total x := by
  classical
  let H := histories.filter (fun x => t ≤ tagMinority S (s x))
  let c := (24 / 25 : ℝ) ^ (α * t - 8 * S.card)
  change (∑ x ∈ H, w x * accepted x) ≤ c * _
  have hPer (x : X) (hx : x ∈ H) : accepted x ≤ c * total x := by
    have ht : t ≤ tagMinority S (s x) := (Finset.mem_filter.mp hx).2
    have hExp : α * (tagMinority S (s x) : ℝ) - 8 * S.card ≤ G.disagreements S (s x) := by
      exact VerifiedMilestones.lemma_3_16 G 8 hDegree α hα hG S (s x)
    have hExponent : α * t - 8 * S.card ≤ G.disagreements S (s x) :=
      (sub_le_sub_right (mul_le_mul_of_nonneg_left ht hα) _).trans hExp
    have hPower := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (24 / 25 : ℝ))
      (by norm_num : (24 / 25 : ℝ) ≤ 1) hExponent
    rw [Real.rpow_natCast] at hPower
    exact (hHistory x).trans (mul_le_mul_of_nonneg_right hPower (htotal x))
  calc
    _ ≤ ∑ x ∈ H, w x * (c * total x) :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hPer x hx) (hw x)
    _ = c * ∑ x ∈ H, w x * total x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
        mul_nonneg (hw x) (htotal x)

end QSampVerif
