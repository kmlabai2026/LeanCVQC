import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialLayerRows
import Theorems.Lem_QSampVerif_CCZNativeOriginalResourceInputPad
import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- The ciphertext column for one original use at its actual six
working packets and all ten scheduled loaded resources. -/
noncomputable def nativeUseLayerInitialCipherColumn (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (a : Qubits 6) (x : RegisterBasis v 6 × Tail v split tr) : ℂ :=
  (∏ j : Fin 6, cipherBasis v π (nativeUseOriginalWorkingPads p j) (a j) (x.1 j)) *
    nativeUseOriginalCipherResourceTail v split tr π p b 0 10 x.2

private theorem nativeUseInitialColumn_applyPad {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (a : Qubits 6)
    (x : RegisterBasis v 6 × Tail v split tr) :
    let F := packetBankPadMatrix π (nativeUseOriginalWorkingPads p)
    let G := nativeUseResourceTailPadMatrix v split tr π p 0 10
    ((F ⊗ₖ G) *ᵥ nativeUseLayerInitialClearColumn v split tr b a) x =
      nativeUseLayerInitialCipherColumn v split tr π p b a x := by
  intro F G
  let w (u : RegisterBasis v 6) := ∏ j : Fin 6, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (a j) (u j)
  let r := nativeUseClearResourceTail v split tr b 0 10
  have hw : nativeUseLayerInitialClearColumn v split tr b a = fun z => w z.1 * r z.2 :=
    funext fun z => mul_comm _ _
  rw [hw]
  obtain ⟨i,j⟩ := x
  refine (tensorColumn_mulVec F G w r i j).trans ?_
  have hR := congrFun (nativeUseResourceTailPadMatrix_mulVec_clear v split tr π p b 0 10) j
  have hW : (F *ᵥ w) i = ∏ j : Fin 6, cipherBasis v π (nativeUseOriginalWorkingPads p j) (a j) (i j) := by
    let ψ (a' : Qubits 6) (_ : Unit) : ℂ := if a' = a then 1 else 0
    let k := nativeUseOriginalWorkingPads p
    have hw' : w = fun z => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ z () := by
      funext z
      simp only [w,encodeRegister,ψ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold F
    rw [hw',packetBankPadMatrix_mulVec]
    change applyRegisterPads π k (encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ) i () = _
    rw [applyRegisterPads_encodeRegister]
    simp only [encodeRegister,ψ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  exact congrArg₂ (· * ·) hW hR

/-- A product matrix maps a product column to the product of its
individual images, in the unchanged ordered tuple basis. -/
theorem matrixProductColumn_mulVec {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (M : I → Matrix A A ℂ) (u : I → A → ℂ) (a : I → A) :
    ((Matrix.of fun x y : I → A => ∏ i, M i (x i) (y i)) *ᵥ (fun x => ∏ i, u i (x i))) a =
      ∏ i, (M i *ᵥ u i) (a i) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i x => M i (a i) x * u i x) |>.symm

/-- The actual initial joint pad sends any coherent logical working state
to the fourteen physical ciphertext kernel columns, with the same jointly
entangled reference kept throughout the original 140-use schedule. -/
theorem nativeUseLayerOriginalPadMatrix_initial_mulVec {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (φ : (Fin 14 → Qubits 6) → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 (fun a r => φ (nativeUseLayerInitialLogicalEquiv a) r)) x =
      ∑ a : Fin 14 → Qubits 6, (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) ((E x).1 i)) *
        φ a (E x).2 := by
  intro E
  let Q (i : Fin 14) := packetBankPadMatrix π (nativeUseOriginalWorkingPads (p i)) ⊗ₖ
    nativeUseResourceTailPadMatrix v split tr π (p i) 0 10
  let A := RegisterBasis v 6 × Tail v split tr
  let M : Matrix (Fin 14 → A) (Fin 14 → A) ℂ := Matrix.of fun z y => ∏ i, Q i (z i) (y i)
  let P := M ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let ξ := nativeUseClearLayerEncode v split tr b 0 (fun a r => φ (nativeUseLayerInitialLogicalEquiv a) r)
  let u (a : Fin 14 → Qubits 6) (z : (Fin 14 → A) × Ref) :=
    (∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) (z.1 i)) * φ a z.2
  have hP : nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 = P.submatrix E E :=
    nativeUseLayerOriginalPadMatrix_initial v split tr π b p
  have hξ : ξ ∘ E.symm = ∑ a, u a := by
    funext z
    have h := nativeUseClearLayerEncode_initial (v := v) split tr b φ (E.symm z)
    change ξ (E.symm z) = ∑ a, u a (E (E.symm z)) at h
    rw [E.apply_symm_apply] at h
    simp only [Function.comp_apply,Finset.sum_apply]
    exact h
  change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) x = _
  rw [hP,Matrix.submatrix_mulVec_equiv,hξ,Function.comp_apply,Matrix.mulVec_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let z := E x
  let V (y : Fin 14 → A) := ∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) (y i)
  unfold P
  change ((M ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ (fun y => V y.1 * φ a y.2)) (z.1,z.2) = _
  rw [tensorColumn_mulVec,Matrix.one_mulVec]
  have h := matrixProductColumn_mulVec Q (fun i => nativeUseLayerInitialClearColumn v split tr (b i) (a i)) z.1
  change (M *ᵥ V) z.1 = _ at h
  rw [h]
  apply congrArg (· * φ a z.2)
  apply Finset.prod_congr rfl
  intro i _
  exact nativeUseInitialColumn_applyPad split tr π (p i) (b i) (a i) (z.1 i)

end QSampVerif.CCZInjection
