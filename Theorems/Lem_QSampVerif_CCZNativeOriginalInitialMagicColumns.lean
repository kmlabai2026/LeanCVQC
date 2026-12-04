import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialCipherRows
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

private def nativeUseWorkingSplit : Qubits 6 ≃ Qubits 3 × Qubits 3 :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Bool)

private def nativeUseLayerWorkingSplit :
    (Fin 14 → Qubits 6) ≃ NativeUseLayerData × NativeUseLayerData :=
  (Equiv.piCongrRight fun _ : Fin 14 => nativeUseWorkingSplit).trans
    (Equiv.arrowProdEquivProdArrow (Fin 14) (fun _ => Qubits 3) (fun _ => Qubits 3))

private theorem nativeUseWorkingSplit_symm_magic (x : Qubits 3 × Qubits 3) (r : Fin 3) :
    nativeUseWorkingSplit.symm x (r.castAdd 3) = x.1 r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (Sum.elim x.1 x.2) (e.symm (e (.inl r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem nativeUseWorkingSplit_symm_data (x : Qubits 3 × Qubits 3) (r : Fin 3) :
    nativeUseWorkingSplit.symm x (r.natAdd 3) = x.2 r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (Sum.elim x.1 x.2) (e.symm (e (.inr r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem nativeUseLayerLoadMagic_split {Ref : Type*}
    (ψ : NativeUseLayerData → Ref → ℂ) (a d : NativeUseLayerData) (r : Ref) :
    nativeUseLayerLoadMagic ψ (nativeUseLayerInitialLogicalEquiv.symm (nativeUseLayerWorkingSplit.symm (a,d))) r =
      ψ d r * ∏ i : Fin 14, (magicState (a i 0,a i 1,a i 2) : ℂ) := by
  let E := nativeUseLayerInitialLogicalEquiv
  let x := nativeUseLayerWorkingSplit.symm (a,d)
  have hBits (i : Fin 14) : nativeUseLayerInitialBits (E.symm x) i = x i :=
    congrFun (E.apply_symm_apply x) i
  change nativeUseLayerLoadMagic ψ (E.symm x) r = _
  unfold nativeUseLayerLoadMagic
  simp only [hBits]
  have hD : (fun i : Fin 14 => ![x i 3,x i 4,x i 5]) = d := by
    funext i j
    have h (t : Fin 3) : x i (t.natAdd 3) = d i t := nativeUseWorkingSplit_symm_data (a i,d i) t
    calc
      ![x i 3,x i 4,x i 5] j = x i (j.natAdd 3) := by fin_cases j <;> rfl
      _ = d i j := h j
  have hA (i : Fin 14) :
      (x i 0,x i 1,x i 2) = (a i 0,a i 1,a i 2) :=
    Prod.ext (nativeUseWorkingSplit_symm_magic (a i,d i) 0)
      (Prod.ext (nativeUseWorkingSplit_symm_magic (a i,d i) 1) (nativeUseWorkingSplit_symm_magic (a i,d i) 2))
  change ψ (fun i => ![x i 3,x i 4,x i 5]) r * (∏ i, (magicState (x i 0,x i 1,x i 2) : ℂ)) = _
  rw [hD]
  simp only [hA]

/-- Six working ciphertext coordinates separate exactly into the
three original magic columns and the three outer-code data columns. -/
theorem nativeUseLayerInitialCipherColumn_split {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (a d : Qubits 3) (x : RegisterBasis v 6 × Tail v split tr) :
    let k := nativeUseOriginalWorkingPads p
    nativeUseLayerInitialCipherColumn v split tr π p b (nativeUseWorkingSplit.symm (a,d)) x =
      ((∏ j : Fin 3, cipherBasis v π (k (j.castAdd 3)) (a j) (x.1 (j.castAdd 3))) *
        ∏ j : Fin 3, cipherBasis v π (k (j.natAdd 3)) (d j) (x.1 (j.natAdd 3))) *
      nativeUseOriginalCipherResourceTail v split tr π p b 0 10 x.2 := by
  intro k
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let f (j : Fin 6) := cipherBasis v π (k j) (nativeUseWorkingSplit.symm (a,d) j) (x.1 j)
  change (∏ j, f j) * _ = _
  rw [← e.prod_comp f,Fintype.prod_sum_type]
  have hA (j : Fin 3) : f (e (.inl j)) =
      cipherBasis v π (k (j.castAdd 3)) (a j) (x.1 (j.castAdd 3)) := by
    change cipherBasis v π (k (j.castAdd 3)) (nativeUseWorkingSplit.symm (a,d) (j.castAdd 3)) (x.1 (j.castAdd 3)) = _
    rw [nativeUseWorkingSplit_symm_magic]
  have hD (j : Fin 3) : f (e (.inr j)) =
      cipherBasis v π (k (j.natAdd 3)) (d j) (x.1 (j.natAdd 3)) := by
    change cipherBasis v π (k (j.natAdd 3)) (nativeUseWorkingSplit.symm (a,d) (j.natAdd 3)) (x.1 (j.natAdd 3)) = _
    rw [nativeUseWorkingSplit_symm_data]
  simp only [hA,hD]

private theorem loadedProduct_sum {I A X : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype X]
    (e : X ≃ (I → A) × (I → A)) (f : X → ℂ) (M P : I → A → ℂ) (C : A → ℂ)
    (g : I → ℂ) (ψ : (I → A) → ℂ)
    (hf : ∀ a d : I → A, f (e.symm (a,d)) =
      (∏ i, M i (a i) * C (a i)) * ((∏ i, P i (d i)) * ψ d * ∏ i, g i)) :
    (∑ a, f a) =
      (∏ i, ∑ a, M i a * C a) * (∏ i, g i) *
        ∑ d : I → A, (∏ i, P i (d i)) * ψ d := by
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]
  simp only [hf,← Finset.sum_mul,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i t => M i t * C t)]
  let A' := ∏ i, ∑ a, M i a * C a
  let B := ∏ i, g i
  let D := ∑ d : I → A, (∏ i, P i (d i)) * ψ d
  change A' * (D * B) = A' * B * D
  rw [mul_comm D B,← mul_assoc]

attribute [local irreducible] nativeUseLayerOriginalPadMatrix nativeUseLayerInitialCipherColumn
  nativeUseClearLayerEncode nativeUseLayerInitialEquiv nativeUseOriginalCipherResourceTail

private theorem loadedCipherProduct_sum {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (z : Fin 14 → RegisterBasis v 6 × Tail v split tr)
    (χ : (Fin 14 → Qubits 6) → ℂ) (ψ : NativeUseLayerData → ℂ)
    (hχ : ∀ a d : NativeUseLayerData, χ (nativeUseLayerWorkingSplit.symm (a,d)) =
      ψ d * ∏ i : Fin 14, (magicState (a i 0,a i 1,a i 2) : ℂ)) :
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z i).1 ∘ Fin.castAdd 3)
    let g (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z i).2
    let D := ∑ d : NativeUseLayerData,
      (∏ i : Fin 14, ∏ j : Fin 3, cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z i).1 (j.natAdd 3))) * ψ d
    (∑ a : Fin 14 → Qubits 6, (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z i)) * χ a) =
      (∏ i, m i) * (∏ i, g i) * D := by
  intro k m g D
  let S := nativeUseLayerWorkingSplit
  let f (a : Fin 14 → Qubits 6) :=
    (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z i)) * χ a
  let M (i : Fin 14) (a : Qubits 3) := ∏ j : Fin 3,
    cipherBasis v π (k i (j.castAdd 3)) (a j) ((z i).1 (j.castAdd 3))
  let P (i : Fin 14) (d : Qubits 3) := ∏ j : Fin 3,
    cipherBasis v π (k i (j.natAdd 3)) (d j) ((z i).1 (j.natAdd 3))
  let C (a : Qubits 3) := (magicState (a 0,a 1,a 2) : ℂ)
  have hAt (a d : NativeUseLayerData) :
      f (S.symm (a,d)) = (∏ i, M i (a i) * C (a i)) * (((∏ i, P i (d i)) * ψ d) * ∏ i, g i) := by
    have hQ (i : Fin 14) : nativeUseLayerInitialCipherColumn v split tr π (p i) (b i)
        (S.symm (a,d) i) (z i) = (M i (a i) * P i (d i)) * g i :=
      nativeUseLayerInitialCipherColumn_split split tr π (p i) (b i) (a i) (d i) (z i)
    have hC : χ (S.symm (a,d)) = ψ d * ∏ i, C (a i) := hχ a d
    have hProd : (∏ i : Fin 14, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i)
        (S.symm (a,d) i) (z i)) = ∏ i, (M i (a i) * P i (d i)) * g i :=
      Finset.prod_congr rfl (fun i _ => hQ i)
    have hLeft : f (S.symm (a,d)) = (∏ i, (M i (a i) * P i (d i)) * g i) * (ψ d * ∏ i, C (a i)) :=
      congrArg₂ (fun u v : ℂ => u * v) hProd hC
    have hRight : (∏ i, (M i (a i) * P i (d i)) * g i) * (ψ d * ∏ i, C (a i)) =
        (∏ i, M i (a i) * C (a i)) * (((∏ i, P i (d i)) * ψ d) * ∏ i, g i) := by
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    exact hLeft.trans hRight
  let A (i : Fin 14) := ∑ a : Qubits 3, M i a * C a
  have hSum : (∑ a, f a) = (∏ i, A i) * (∏ i, g i) * D :=
    loadedProduct_sum S f M P C g ψ hAt
  have hM : (∏ i, A i) = ∏ i, m i :=
    Finset.prod_congr rfl (fun _ _ => rfl)
  exact hSum.trans (congrArg (fun r : ℂ => r * (∏ i, g i) * D) hM)

/-- Loading fourteen original good child triples under their retained
keys gives exactly the product of those ciphertext columns, the single
coherent encoded data state and the original selected resource bank. -/
theorem nativeUseLayerOriginalPadMatrix_loadMagic {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerData → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let z := E x
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z.1 i).1 ∘ Fin.castAdd 3)
    let g (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2
    let D := ∑ d : NativeUseLayerData,
      (∏ i : Fin 14, ∏ j : Fin 3, cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z.1 i).1 (j.natAdd 3))) *
        ψ d z.2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic ψ)) x =
      (∏ i, m i) * (∏ i, g i) * D := by
  intro E z k m g D
  let L := nativeUseLayerInitialLogicalEquiv
  let χ (a : Fin 14 → Qubits 6) (r : Ref) := nativeUseLayerLoadMagic ψ (L.symm a) r
  have hχ : nativeUseLayerLoadMagic ψ = fun a r => χ (L a) r := by
    funext a r
    unfold χ
    rw [L.symm_apply_apply]
  let f (a : Fin 14 → Qubits 6) :=
    (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z.1 i)) * χ a z.2
  have hFirst :
      (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
        nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic ψ)) x = ∑ a, f a := by
    exact (congrArg (fun g => (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 g) x) hχ).trans
      (nativeUseLayerOriginalPadMatrix_initial_mulVec v split tr π p b χ x)
  have hSum : (∑ a, f a) = (∏ i, m i) * (∏ i, g i) * D :=
    loadedCipherProduct_sum split tr π p b z.1 (fun a => χ a z.2) (fun d => ψ d z.2)
      (fun a d => nativeUseLayerLoadMagic_split ψ a d z.2)
  exact hFirst.trans hSum

end QSampVerif.CCZInjection
