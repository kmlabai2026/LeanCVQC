import Theorems.Lem_QSampVerif_RSPTagCheckedPorts
import Theorems.Lem_QSampVerif_RSPTagLiteralAverage

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open scoped Matrix Kronecker Classical MatrixOrder ComplexOrder

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private abbrev Checked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fin (Fintype.card (RSPCheckedTagEdge r S))
private abbrev Ports (r : ℕ) := RSPTagVertex r × Fin 8
private abbrev Unchecked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  {p : Ports r // p ∉ Set.range (rspCheckedTagPort r S)}

@[instance_reducible] private noncomputable def uncheckedTagPortsFintype {I A : Type*} [Fintype A] (port : I ↪ A) :
    Fintype {p : A // p ∉ Set.range port} :=
  @Subtype.fintype _ (fun p => p ∉ Set.range port) (fun _ => Classical.propDecidable _) inferInstance

private theorem rspCheckedTag_product {I A : Type*} [Fintype I] [Fintype A]
    (port : I ↪ A) (f : A → ℂ) :
    letI := uncheckedTagPortsFintype port
    (∏ p, f p) = (∏ p : I, f (port p)) * ∏ p : {p : A // p ∉ Set.range port}, f p.val := by
  let C := {p : A // p ∉ Set.range port}
  let _ := uncheckedTagPortsFintype port
  let E : I ⊕ C ≃ A := ((Equiv.ofInjective port port.injective).sumCongr (Equiv.refl C)).trans
    (Equiv.sumCompl (fun p => p ∈ Set.range port))
  have h := (Equiv.prod_comp E f).symm
  rw [Fintype.prod_sum_type] at h
  exact h

/-- The checked input includes its independent uniform private label
probability. Each untouched port retains its fixed physical matrix. -/
noncomputable def checkedTagSite {I A : Type*} (port : I ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ)
    (p : A) : Matrix Bool Bool ℂ :=
  @dite _ (p ∈ Set.range port) (Classical.propDecidable _)
    (fun _ => (1/10 : ℂ) • orientedSourceTagState (b p) (a p)) (fun hp => U ⟨p,hp⟩)

noncomputable def checkedTagSiteProduct {I A : Type*} [Fintype A] (port : I ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    Matrix (A → Bool) (A → Bool) ℂ :=
  Matrix.of fun x y => ∏ p, checkedTagSite port b a U p (x p) (y p)

noncomputable def uncheckedTagSiteProduct {I A : Type*} [Fintype A] (port : I ↪ A)
    (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    Matrix ({p : A // p ∉ Set.range port} → Bool) ({p : A // p ∉ Set.range port} → Bool) ℂ :=
  letI := uncheckedTagPortsFintype port
  Matrix.of fun x y => ∏ p, U p (x p) (y p)

theorem tagSiteProduct_nonneg {I : Type*} [Fintype I]
    (U : I → Matrix Bool Bool ℂ) (hU : ∀ i, 0 ≤ U i) :
    0 ≤ (Matrix.of fun x y : I → Bool => ∏ i, U i (x i) (y i)) := by
  choose K hK using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hU i)
  let T : Matrix (I → Bool) (I → Bool) ℂ := Matrix.of fun x y => ∏ i, K i (x i) (y i)
  have hProduct : (Matrix.of fun x y : I → Bool => ∏ i, U i (x i) (y i)) = Tᴴ * T := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T, star_prod,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (z : Bool) => star (K i z (x i)) * K i z (y i))]
    apply Finset.prod_congr rfl
    intro i _
    exact congrFun (congrFun (hK i) (x i)) (y i)
  rw [hProduct]
  exact (Matrix.posSemidef_conjTranspose_mul_self T).nonneg

theorem uncheckedTagSiteProduct_nonneg {I A : Type*} [Fintype A] (port : I ↪ A)
    (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) (hU : ∀ i, 0 ≤ U i) :
    0 ≤ uncheckedTagSiteProduct port U :=
  @tagSiteProduct_nonneg _ (uncheckedTagPortsFintype port) U hU

noncomputable def checkedTagPairProduct {A : Type*} (n : ℕ) (port : Fin n × Bool ↪ A)
    (b : A → Bool) (a : A → Axis × Bool) : Matrix (TagPairs n) (TagPairs n) ℂ :=
  tagTensor n fun i => rspTagPairInput (b (port (i,false))) (b (port (i,true))) (a (port (i,false)),a (port (i,true)))

/-- Product of the physical tag states restricted to the chosen pair
coordinates, with every other supplied tag retained in its own chart. -/
def tagBankFactorization {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) : Prop :=
    (checkedTagSiteProduct port b a U).submatrix E.symm E.symm =
      checkedTagPairProduct n port b a ⊗ₖ uncheckedTagSiteProduct port U

private theorem tagBank_input_factor {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (hPair : ∀ u i, tagPairsCoordinates n (E u).1 i = (u (port (i,false)),u (port (i,true))))
    (hRest : ∀ u (p : {p : A // p ∉ Set.range port}), (E u).2 p = u p.val)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    tagBankFactorization n port E b a U := by
  unfold tagBankFactorization checkedTagSiteProduct checkedTagPairProduct uncheckedTagSiteProduct
  ext ⟨x,u⟩ ⟨y,w⟩
  let p := E.symm (x,u)
  let q := E.symm (y,w)
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.of_apply]
  rw [rspCheckedTag_product port, Fintype.prod_prod_type, tagTensor_apply]
  have hp : E p = (x,u) := E.apply_symm_apply _
  have hq : E q = (y,w) := E.apply_symm_apply _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hx := hPair p i
    have hy := hPair q i
    rw [hp] at hx
    rw [hq] at hy
    rw [Fintype.prod_bool, hx, hy]
    have hSite (j : Bool) : checkedTagSite port b a U (port (i,j)) = (1 / 10 : ℂ) •
        orientedSourceTagState (b (port (i,j))) (a (port (i,j))) := dif_pos ⟨(i,j),rfl⟩
    rw [hSite true, hSite false]
    simp only [rspTagPairInput, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    have hx := hRest p i
    have hy := hRest q i
    rw [hp] at hx
    rw [hq] at hy
    change checkedTagSite port b a U i.val (p i.val) (q i.val) = U i (u i) (w i)
    rw [← hx, ← hy]
    exact congrFun (congrFun (dif_neg i.property) (u i)) (w i)

/-- The independent uniform private labels of the measured ideal pairs
have exactly their original physical matrix entries, after reindexing
only their original ports away from the remaining tag reference. -/
theorem rspCheckedTagBasis_factor (b : RSPTagVertex r → Bool) (a : Ports r → Axis × Bool)
    (U : Unchecked r S → Matrix Bool Bool ℂ) :
    tagBankFactorization (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagPort r S)
      (rspCheckedTagBasis r S) (fun p => b p.1) a U :=
  tagBank_input_factor (Fintype.card (RSPCheckedTagEdge r S)) (rspCheckedTagPort r S)
    (rspCheckedTagBasis r S) (rspCheckedTagBasis_at r S) (rspCheckedTagBasis_rest r S) (fun p => b p.1) a U

end QSampVerif.HNTest
