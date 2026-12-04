import Theorems.Lem_QSampVerif_RSPTagCheckedPorts
import Theorems.Lem_QSampVerif_RSPTagLiteralAverage

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest

open scoped Matrix Kronecker Classical

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

private abbrev Checked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  Fin (Fintype.card (RSPCheckedTagEdge r S))
private abbrev Ports (r : ℕ) := RSPTagVertex r × Fin 8
private abbrev Unchecked (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r)) :=
  {p : Ports r // p ∉ Set.range (rspCheckedTagPort r S)}

private theorem rspCheckedTag_product {I A : Type*} [Fintype I] [Fintype A]
    (port : I ↪ A) (f : A → ℂ) :
    (∏ p, f p) = (∏ p : I, f (port p)) * ∏ p : {p : A // p ∉ Set.range port}, f p.val := by
  let C := {p : A // p ∉ Set.range port}
  let E : I ⊕ C ≃ A := ((Equiv.ofInjective port port.injective).sumCongr (Equiv.refl C)).trans
    (Equiv.sumCompl (fun p => p ∈ Set.range port))
  have h := (Equiv.prod_comp E f).symm
  rw [Fintype.prod_sum_type] at h
  exact h

/-- Product of the physical tag states restricted to the chosen pair
coordinates, with every other supplied tag retained in its own chart. -/
def tagBankFactorization {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) : Prop :=
    let site (p : A) : Matrix Bool Bool ℂ :=
      if hp : p ∈ Set.range port then (1/10 : ℂ) • orientedSourceTagState (b p) (a p) else U ⟨p,hp⟩
    let full : Matrix (A → Bool) (A → Bool) ℂ := Matrix.of fun x y => ∏ p, site p (x p) (y p)
    let pair (i : Fin n) :=
      rspTagPairInput (b (port (i,false))) (b (port (i,true))) (a (port (i,false)),a (port (i,true)))
    let rest : Matrix ({p : A // p ∉ Set.range port} → Bool) ({p : A // p ∉ Set.range port} → Bool) ℂ :=
      Matrix.of fun x y => ∏ p, U p (x p) (y p)
    full.submatrix E.symm E.symm = tagTensor n pair ⊗ₖ rest

private theorem tagBank_input_factor {A : Type*} [Fintype A] (n : ℕ) (port : Fin n × Bool ↪ A)
    (E : (A → Bool) ≃ TagPairs n × ({p : A // p ∉ Set.range port} → Bool))
    (hPair : ∀ u i, tagPairsCoordinates n (E u).1 i = (u (port (i,false)),u (port (i,true))))
    (hRest : ∀ u (p : {p : A // p ∉ Set.range port}), (E u).2 p = u p.val)
    (b : A → Bool) (a : A → Axis × Bool) (U : {p : A // p ∉ Set.range port} → Matrix Bool Bool ℂ) :
    tagBankFactorization n port E b a U := by
  unfold tagBankFactorization
  intro site full pair rest
  ext ⟨x,u⟩ ⟨y,w⟩
  let p := E.symm (x,u)
  let q := E.symm (y,w)
  change (∏ z, site z (p z) (q z)) = tagTensor n pair x y * ∏ z, U z (u z) (w z)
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
    have hSite (j : Bool) : site (port (i,j)) = (1 / 10 : ℂ) •
        orientedSourceTagState (b (port (i,j))) (a (port (i,j))) := dif_pos ⟨(i,j),rfl⟩
    rw [hSite true, hSite false]
    simp only [rspTagPairInput, pair, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  · apply Finset.prod_congr rfl
    intro i _
    have hx := hRest p i
    have hy := hRest q i
    rw [hp] at hx
    rw [hq] at hy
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
