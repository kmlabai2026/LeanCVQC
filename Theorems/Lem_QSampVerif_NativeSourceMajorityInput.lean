import Theorems.Lem_QSampVerif_NativeSourceGraphTagBank
import Theorems.Lem_QSampVerif_MinoritySourceOrientation
import Theorems.Lem_QSampVerif_TagComposition
import Theorems.Lem_QSampVerif_RSPOrientedPreparationInput

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms NativeMeasurement
open scoped Matrix Kronecker Classical

theorem orientedSourceTagState_flip_transpose (b : Bool) (label : Axis × Bool) :
    orientedSourceTagState (!b) label = (orientedSourceTagState b label)ᵀ := by
  have h := sourceTagState_hermitian label.1 label.2
  ext x y
  cases b
  · exact congrFun (congrFun h y) x
  · exact (congrFun (congrFun h x) y).symm

variable (r : ℕ) [NeZero r] (S : Finset (RSPTagVertex r))

/-- The majority orientation outside designated source defects. -/
def nativeSourceMajority (s : RSPTagVertex r → Bool) : Bool :=
  if (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card ≤
      (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card then true else false

def nativeSourceMinoritySites (s : RSPTagVertex r → Bool) : Finset (RSPTagVertex r) :=
  Finset.univ.filter fun v => v ∉ S ∧ s v ≠ nativeSourceMajority r S s

theorem nativeSourceMinoritySites_card (s : RSPTagVertex r → Bool) :
    (nativeSourceMinoritySites r S s).card = tagMinority S s := by
  unfold nativeSourceMinoritySites nativeSourceMajority tagMinority
  split
  · next h =>
    rw [min_eq_left h]
    congr 1
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases s v <;> simp
  · next h =>
    rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    congr 1
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases s v <;> simp

/-- In the pristine computation tensor choose the common majority
orientation. At a marked defect the computation coordinate keeps the
same input orientation as before. -/
noncomputable def nativeSourceMajorityComputation (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Axis × Bool) (v : RSPTagVertex r) : Matrix Bool Bool ℂ :=
  orientedSourceTagState (if v ∈ S then s v else nativeSourceMajority r S s) (label v)

theorem nativeSourceMajorityComputation_transpose (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Axis × Bool) (v : RSPTagVertex r) :
    orientedSourceTagState (s v) (label v) =
      if v ∈ nativeSourceMinoritySites r S s then (nativeSourceMajorityComputation r S s label v)ᵀ
      else nativeSourceMajorityComputation r S s label v := by
  by_cases hv : v ∈ S
  · have hU : v ∉ nativeSourceMinoritySites r S s := fun h => (Finset.mem_filter.mp h).2.1 hv
    rw [if_neg hU]
    simp only [nativeSourceMajorityComputation,if_pos hv]
  · by_cases hs : s v = nativeSourceMajority r S s
    · have hU : v ∉ nativeSourceMinoritySites r S s := fun h => (Finset.mem_filter.mp h).2.2 hs
      rw [if_neg hU]
      simp only [nativeSourceMajorityComputation,if_neg hv,hs]
    · have hf : s v = !(nativeSourceMajority r S s) := by
        cases hc : nativeSourceMajority r S s <;> cases hb : s v <;> simp_all
      have hU : v ∈ nativeSourceMinoritySites r S s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hs⟩
      rw [if_pos hU,hf,orientedSourceTagState_flip_transpose]
      simp only [nativeSourceMajorityComputation,if_neg hv]

/-- At any fixed original source label history, reindex the same
supplied banks into their actual tag factors and pristine computation
factors. Only the computation minority is replaced by signed Paulis
on a shared tape; the original tag input remains intact. -/
theorem nativeSourceGraphMajorityInput (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Axis × Bool) (tag : RSPTagVertex r → Fin 8 → Matrix Bool Bool ℂ)
    (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ)
    (hBank : ∀ v x y, bank (rspTagVertexOrder r v) x y =
      ∏ j, Fin.cases (orientedSourceTagState (s v) (label v)) (tag v) j (x j) (y j))
    (t : ℕ) (ht : tagMinority S s ≤ t) :
    let U := nativeSourceMinoritySites r S s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r S s).trans_le ht
    let A := nativeSourceMajorityComputation r S s label
    let qOf (tape : Fin t → Fin 4) := (minorityOrientationTape U hU tape).1
    let Q (tape : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf tape ⟨v,h⟩ else 0
    let tags : Matrix (RSPTagVertex r × Fin 8 → Bool) (RSPTagVertex r × Fin 8 → Bool) ℂ :=
      Matrix.of fun x y => ∏ p : RSPTagVertex r × Fin 8, tag p.1 p.2 (x p) (y p)
    let e := nativeSourceGraphTagBasis r
    (nativeSourceUnreadBankInput bank 0).submatrix e.symm e.symm =
      tags ⊗ₖ ((2 : ℂ)^t • (((4 : ℂ)^t)⁻¹ • ∑ tape : Fin t → Fin 4,
        ((2 : ℂ)^U.card / (2 : ℂ)^t) • (∏ i : U, orientationPauliSign (qOf tape i)) •
          (Q tape * orientationProduct A * (Q tape)ᴴ))) := by
  intro U hU A qOf Q tags e
  have h := nativeSourceGraphTagBasis_product r bank
    (fun v => Fin.cases (orientedSourceTagState (s v) (label v)) (tag v)) hBank
  have hSplit : (nativeSourceUnreadBankInput bank 0).submatrix e.symm e.symm =
      tags ⊗ₖ orientationProduct (fun v => orientedSourceTagState (s v) (label v)) := by
    simpa only [e,tags,Fin.cases_zero,Fin.cases_succ,orientationProduct] using h
  rw [hSplit,funext (nativeSourceMajorityComputation_transpose r S s label)]
  exact congrArg (tags ⊗ₖ ·) (minorityOrientation_tape_conjugation t U hU A)

private theorem sourceComputationProduct_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Matrix Bool Bool ℂ) (ψ : V → Bool → ℂ) :
    orientationProduct P *ᵥ (fun x => ∏ v, ψ v (x v)) = fun x => ∏ v, (P v *ᵥ ψ v) (x v) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, orientationProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun v (b : Bool) => P v (x v) b * ψ v b)).symm

/-- The majority input factors into the literal original X/T bank pad
and the corresponding known plaintext ket, in the same original
row-major computation chart. -/
theorem nativeSourceMajorityComputation_initialPad (s : RSPTagVertex r → Bool)
    (label : RSPTagVertex r → Axis × Bool) (x : RSPTagVertex r → Bool) (t : RSPTagVertex r → ZMod 8) :
    let b (v : RSPTagVertex r) := if v ∈ S then s v else nativeSourceMajority r S s
    let u (v : RSPTagVertex r) :=
      let p := computationSiteLabel (label v).1 (label v).2
      if b v then p.conjugate else p
    let key (v : RSPTagVertex r) := rspInitialPadKey (u v) (x v) (t v)
    let G := orientationProduct (fun v => padXT (key v).1 (key v).2)
    let ψ (z : RSPTagVertex r → Bool) := ∏ v, (computationSiteLabel (label v).1 (label v).2).unpadded (z v)
    let φ := G *ᵥ ψ
    orientationProduct (nativeSourceMajorityComputation r S s label) = Matrix.vecMulVec φ (star φ) := by
  intro b u key G ψ φ
  let K (v : RSPTagVertex r) := padXT (key v).1 (key v).2
  let g (v : RSPTagVertex r) := K v *ᵥ (u v).unpadded
  have hSite (v : RSPTagVertex r) :
      nativeSourceMajorityComputation r S s label v = Matrix.vecMulVec (g v) (star (g v)) := by
    have h : nativeSourceMajorityComputation r S s label v = orientedSourceTagState (b v) (label v) := rfl
    rw [h]
    rcases hLabel : label v with ⟨w,z⟩
    cases hb : b v
    · simpa only [orientedSourceTagState,Bool.false_eq_true,if_false,u,key,g,K,hb,hLabel]
        using sourceTagState_initialPad w z (x v) (t v)
    · simpa only [orientedSourceTagState,if_true,u,key,g,K,hb,hLabel]
        using sourceTagState_conjugated_initialPad w z (x v) (t v)
  have hPlain (v : RSPTagVertex r) : (u v).unpadded =
      (computationSiteLabel (label v).1 (label v).2).unpadded := by
    cases h : b v <;> simp only [u,h,Bool.false_eq_true,if_false,if_true,RSPComputationLabel.unpadded_conjugate]
  have hφ : φ = fun q => ∏ v, g v (q v) := by
    have hψ : ψ = fun q => ∏ v, (u v).unpadded (q v) := by simp only [ψ,hPlain]
    change orientationProduct K *ᵥ ψ = _
    rw [hψ]
    exact sourceComputationProduct_mulVec K (fun v => (u v).unpadded)
  rw [funext hSite,hφ]
  ext p q
  simp only [orientationProduct,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_prod,Finset.prod_mul_distrib]

end QSampVerif.HNTest.NativeLabel
