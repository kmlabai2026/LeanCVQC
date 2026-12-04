import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialCipherRows

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- The original working pad acts jointly on the 84 initial working
packets. Their amplitude can contain any coherently correlated child
columns and any untouched external reference. -/
noncomputable def nativeUseInitialWorkingPadMatrix {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) : Matrix (Fin 14 → RegisterBasis v 6) (Fin 14 → RegisterBasis v 6) ℂ :=
  Matrix.of fun a d => ∏ i, packetBankPadMatrix π (nativeUseOriginalWorkingPads (p i)) (a i) (d i)

private theorem tensorIdentity_slice {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (f : A × R → ℂ) (a : A) (r : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ f) (a,r) = (M *ᵥ fun u => f (u,r)) a := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The actual entire original entry pad factors for arbitrary physical
working input, including a flagged child or entanglement with any
other original live packet. The selected prepared resource banks
retain exactly their separate original ciphertext columns. -/
theorem nativeUseLayerOriginalPadMatrix_initial_arbitrary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : (Fin 14 → RegisterBasis v 6) → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let ξ (y : NativeUseLayerRegister v split tr 0 Ref) :=
      ψ (fun i => ((E y).1 i).1) (E y).2 *
        ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E y).1 i).2
    let a (i : Fin 14) := ((E x).1 i).1
    let c (i : Fin 14) := ((E x).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) x =
      (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => ψ u (E x).2)) a *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (c i) := by
  intro E ξ a c
  let A := Fin 14 → RegisterBasis v 6
  let B := Fin 14 → Tail v split tr
  let S : (Fin 14 → RegisterBasis v 6 × Tail v split tr) ≃ A × B :=
    Equiv.arrowProdEquivProdArrow (Fin 14) _ _
  let J := E.trans (S.prodCongr (Equiv.refl Ref))
  let Q (i : Fin 14) := nativeUseResourceTailPadMatrix v split tr π (p i) 0 10
  let M := nativeUseInitialWorkingPadMatrix π p
  let H : Matrix B B ℂ := Matrix.of fun y z => ∏ i, Q i (y i) (z i)
  let N := M ⊗ₖ H
  let f (u : (A × B) × Ref) := ψ u.1.1 u.2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 (u.1.2 i)
  have hP : nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 = (N ⊗ₖ (1 : Matrix Ref Ref ℂ)).submatrix J J := by
    rw [nativeUseLayerOriginalPadMatrix_initial]
    ext u z
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.of_apply,Finset.prod_mul_distrib]
    rfl
  have hξ : ξ ∘ J.symm = f := by
    funext u
    obtain ⟨u,rfl⟩ := J.surjective u
    change ξ (J.symm (J u)) = f (J u)
    rw [Equiv.symm_apply_apply]
    rfl
  let r := (E x).2
  have hAt : J x = ((a,c),r) := rfl
  rw [hP,Matrix.submatrix_mulVec_equiv,hξ,Function.comp_apply,hAt,tensorIdentity_slice]
  let g (z : B) := ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 (z i)
  change ((M ⊗ₖ H) *ᵥ (fun y : A × B => ψ y.1 r * g y.2)) (a,c) = _
  refine (tensorColumn_mulVec M H (fun u => ψ u r) g a c).trans ?_
  apply congrArg ((M *ᵥ fun u => ψ u r) a * ·)
  have hc := matrixProductColumn_mulVec Q (fun i => nativeUseClearResourceTail v split tr (b i) 0 10) c
  change (H *ᵥ g) c = _ at hc
  exact hc.trans (Finset.prod_congr rfl fun i _ =>
    congrFun (nativeUseResourceTailPadMatrix_mulVec_clear v split tr π (p i) (b i) 0 10) (c i))

end QSampVerif.CCZInjection
