import Theorems.Lem_QSampVerif_DistillationAcceptedTree
import Theorems.Lem_QSampVerif_DistillationJointBudget

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Computational basis at all input leaves. -/
def LeafBasis (n : ℕ) : ℕ → Type
  | 0 => Word n
  | h + 1 => Fin 4 → LeafBasis n h

noncomputable instance (n h : ℕ) : Fintype (LeafBasis n h) := by
  induction h with
  | zero =>
    change Fintype (Word n)
    infer_instance
  | succ h ih =>
    letI := ih
    change Fintype (Fin 4 → LeafBasis n h)
    infer_instance

/-- Leaf operators are indexed by the same complete tree as the inputs. -/
def LeafOperators (n : ℕ) : ℕ → Type
  | 0 => Matrix (Word n) (Word n) ℂ
  | h + 1 => Fin 4 → LeafOperators n h

/-- The leaf fault support and measured ciphertext Paulis are common across all
plaintext Kraus indices. -/
inductive CSSOuterTree (n : ℕ) : ℕ → Type
  | leaf (bad : Bool) : CSSOuterTree n 0
  | node {h : ℕ} (paulis : MeasuredPaulis n) (children : Fin 4 → CSSOuterTree n h) :
      CSSOuterTree n (h + 1)

def CSSOuterTree.supportTree {n : ℕ} : {h : ℕ} → CSSOuterTree n h → DistillationTree 4 h
  | _, .leaf bad => .leaf bad
  | _, .node _ children =>
    .node (parentBad fun j => (children j).supportTree.rootBad) (fun j => (children j).supportTree)

def CSSOuterTree.rootReplacement {n : ℕ} : {h : ℕ} → CSSOuterTree n h → Word n × Word n
  | _, .leaf _ => (0, 0)
  | _, .node P children =>
    replacementLabels (selectedBadChild fun j => (children j).supportTree.rootBad) P.x P.z

/-- Instantiate one plaintext refinement at the common outer history. -/
noncomputable def CSSOuterTree.instantiate {n : ℕ} (ideal : Word n → ℂ) :
    {h : ℕ} → CSSOuterTree n h → LeafOperators n h → AcceptedCSSTree n h
  | _, .leaf bad, K => .leaf (if bad then some (K *ᵥ ideal) else none)
  | _, .node P children, K => .node P fun j => (children j).instantiate ideal (K j)

theorem CSSOuterTree.instantiate_support {n h : ℕ} (ideal : Word n → ℂ) (H : CSSOuterTree n h)
    (K : LeafOperators n h) : (H.instantiate ideal K).supportTree = H.supportTree := by
  induction H with
  | leaf bad =>
    cases bad <;> rfl
  | node P children ih =>
    simp only [CSSOuterTree.instantiate, AcceptedCSSTree.supportTree, CSSOuterTree.supportTree, ih]

theorem CSSOuterTree.instantiate_replacement {n h : ℕ} (ideal : Word n → ℂ) (H : CSSOuterTree n h)
    (K : LeafOperators n h) : Distillation.rootReplacement (H.instantiate ideal K) = H.rootReplacement := by
  cases H with
  | leaf bad => rfl
  | node P children =>
    simp only [CSSOuterTree.instantiate, Distillation.rootReplacement, CSSOuterTree.rootReplacement,
      CSSOuterTree.instantiate_support]

/-- Matrix entries of the tensor product of local plaintext operators on the fixed
support, with identity on good leaves. -/
noncomputable def CSSOuterTree.jointOperator {n : ℕ} :
    {h : ℕ} → CSSOuterTree n h → LeafOperators n h → Matrix (LeafBasis n h) (LeafBasis n h) ℂ
  | _, .leaf bad, K => if bad then K else (1 : Matrix (Word n) (Word n) ℂ)
  | _, .node _ children, K =>
    Matrix.of fun x y => ∏ j : Fin 4, (children j).jointOperator (K j) (x j) (y j)

/-- Tensor product of the ideal inputs. -/
noncomputable def idealLeafTensor {n : ℕ} (ideal : Word n → ℂ) :
    (h : ℕ) → LeafBasis n h → ℂ
  | 0 => ideal
  | h + 1 => fun x => ∏ j : Fin 4, idealLeafTensor ideal h (x j)

private theorem idealLeafTensor_normalized {n : ℕ} (ideal : Word n → ℂ) (hNorm : vectorWeight ideal = 1)
    (h : ℕ) : (∑ x : LeafBasis n h, ‖idealLeafTensor ideal h x‖ ^ 2) = 1 := by
  induction h with
  | zero => exact hNorm
  | succ h ih =>
    change (∑ x : Fin 4 → LeafBasis n h, ‖∏ j : Fin 4, idealLeafTensor ideal h (x j)‖ ^ 2) = 1
    simp only [norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) x => ‖idealLeafTensor ideal h x‖ ^ 2)]
    simp only [ih, Finset.prod_const_one]

private theorem CSSOuterTree.jointOperator_apply_node {n h : ℕ} (ideal : Word n → ℂ)
    (P : MeasuredPaulis n) (children : Fin 4 → CSSOuterTree n h) (K : LeafOperators n (h + 1))
    (x : LeafBasis n (h + 1)) :
    ((CSSOuterTree.node P children).jointOperator K *ᵥ idealLeafTensor ideal (h + 1)) x =
      ∏ j : Fin 4, (((children j).jointOperator (K j)) *ᵥ idealLeafTensor ideal h) (x j) := by
  change (∑ y : Fin 4 → LeafBasis n h, (∏ j : Fin 4, (children j).jointOperator (K j) (x j) (y j)) *
    (∏ j : Fin 4, idealLeafTensor ideal h (y j))) = _
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j y => (children j).jointOperator (K j) (x j) y *
    idealLeafTensor ideal h y)).symm

private theorem CSSOuterTree.instantiate_leafMass {n h : ℕ} (V : AddSubgroup (Word n)) (s : ℂ)
    (H : CSSOuterTree n h) (K : LeafOperators n h) :
    leafMass V s (H.instantiate (cssAmplitudes V s) K) =
      ∑ x : LeafBasis n h, ‖(H.jointOperator K *ᵥ idealLeafTensor (cssAmplitudes V s) h) x‖ ^ 2 := by
  induction H with
  | leaf bad =>
    cases bad
    · change vectorWeight (cssAmplitudes V s) =
        ∑ x : Word n, ‖((1 : Matrix (Word n) (Word n) ℂ) *ᵥ cssAmplitudes V s) x‖ ^ 2
      rw [Matrix.one_mulVec]
      rfl
    · rfl
  | @node h P children ih =>
    change (∏ j : Fin 4, leafMass V s ((children j).instantiate (cssAmplitudes V s) (K j))) = _
    simp only [CSSOuterTree.jointOperator_apply_node, norm_prod, ← Finset.prod_pow, ih]
    exact Fintype.prod_sum fun j x =>
      ‖((children j).jointOperator (K j) *ᵥ idealLeafTensor (cssAmplitudes V s) h) x‖ ^ 2

open Classical in
/-- Below threshold, a correlated accepted tree produces exactly the common root
dyad, with total report mass at most one by the incoming joint Kraus inequality. -/
theorem CSSOuterTree.correlated_density_below_threshold {n h : ℕ} {α : Type*} [Fintype α]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (H : CSSOuterTree n h) (hLeaves : H.supportTree.badLeafCount < 2 ^ h)
    (K : α → LeafOperators n h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
    let kept := cssWithPauli V s H.rootReplacement.1 H.rootReplacement.2
    let mass := ∑ a, treeMass V s (T a)
    (∀ u u', (∑ a, ∑ r : TreeReports n h, rawTreeRoot V s (T a) r u * star (rawTreeRoot V s (T a) r u')) =
      (kept u * star (kept u')) * (mass : ℂ)) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let T := fun a => H.instantiate (cssAmplitudes V s) (K a)
  have hThreshold (a : α) : (T a).supportTree.badLeafCount < 2 ^ h := by
    change (H.instantiate (cssAmplitudes V s) (K a)).supportTree.badLeafCount < 2 ^ h
    rw [CSSOuterTree.instantiate_support]
    exact hLeaves
  have hTotal := kraus_Born_contract (fun a => H.jointOperator (K a)) hKraus
    (idealLeafTensor (cssAmplitudes V s) h)
  rw [idealLeafTensor_normalized _ hNorm h] at hTotal
  simp only [← CSSOuterTree.instantiate_leafMass] at hTotal
  refine ⟨fun u u' => ?_, Finset.sum_nonneg (fun a _ => treeMass_nonneg V s (T a)), ?_⟩
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have h := (rawTreeRoot_density_below_threshold V s hs hNorm (T a) (hThreshold a)).1 u u'
    simpa only [T, CSSOuterTree.instantiate_replacement] using h
  · exact (Finset.sum_le_sum (fun a _ => treeMass_le_leafMass V s hs (T a))).trans hTotal

end QSampVerif.Distillation
