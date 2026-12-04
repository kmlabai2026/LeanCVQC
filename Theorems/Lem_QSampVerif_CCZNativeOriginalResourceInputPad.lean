import Theorems.Lem_QSampVerif_CCZNativeClearState
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices
import Theorems.Lem_QSampVerif_GadgetResourceAssembly
import Theorems.Lem_QSampVerif_GadgetIndexedCNOT
import Theorems.Lem_QSampVerif_CCZPacketBankLayout

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation TriorthogonalCCZ
open scoped Classical Matrix Kronecker

private theorem packetPairPad_hadamardResource (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) :
    (packetPairPadMatrix v π p q *ᵥ (fun x =>
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2)) (a,b) =
      encryptedHadamardResource v π p q a b := by
  simp only [packetPairPadMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [encryptedHadamardResource,encryptPair,rawZIndex,Equiv.coe_refl,Function.comp_id,
    zero_dotProduct,add_zero,PauliBinary.sign_zero,one_mul]
  rfl

private theorem indexedCipherColumn_tensorPad {v : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v))
    (ψ : (I ⊕ J → Bool) → ℂ) (x : I → Report v) (y : J → Report v) :
    let E := Equiv.sumArrowEquivProdArrow I J (Report v)
    let φ := indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    ((packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q) *ᵥ (φ ∘ E.symm)) (x,y) =
      indexedCipherColumn π (Sum.elim p q) ψ (Sum.elim x y) := by
  intro E φ
  let k := Sum.elim p q
  let Q := packetBankPadMatrix π k
  have hQ : Q.submatrix E.symm E.symm = packetBankPadMatrix π p ⊗ₖ packetBankPadMatrix π q :=
    packetBankPadMatrix_tensor (I := I) (J := J) π k
  have h := congrFun (Matrix.submatrix_mulVec_equiv Q (φ ∘ E.symm) E.symm E.symm) (x,y)
  have hφ : (φ ∘ E.symm) ∘ E = φ := by
    funext z
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  change (Q.submatrix E.symm E.symm *ᵥ (φ ∘ E.symm)) (x,y) =
    (Q *ᵥ ((φ ∘ E.symm) ∘ E)) (E.symm (x,y)) at h
  rw [hQ,hφ] at h
  refine h.trans ?_
  unfold Q
  rw [packetBankPadMatrix_mulVec,indexedCipherColumn_removePads]
  rfl

private theorem packetBankPad_controlledResource {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v)) (out : RegisterKeys v 4) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (b : RegisterBasis v 4) :
    let I := BellResourceSite (controlledInputSites split tr)
    let k (j : I) := packetData p q j.1
    let C := controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c
    ((packetBankPadMatrix π k ⊗ₖ packetBankPadMatrix π out) *ᵥ (fun x => C x.1 x.2)) (a,b) =
      controlledResourceCipher split tr π p q out c a b := by
  intro I k C
  let E := Equiv.sumArrowEquivProdArrow I (Fin 4) (Report v)
  let φ := indexedCipherColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩) (cnotResourcePlain split tr c)
  have hφ : (fun x : (I → Report v) × RegisterBasis v 4 => C x.1 x.2) = φ ∘ E.symm := by
    funext x
    have h := controlledResourceCipher_indexed split tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c x.1 x.2
    have hk : (Sum.elim (packetData (fun _ : Fin 8 => (⟨0,0⟩ : Pad (Positions v)))
        (fun _ => ⟨0,0⟩) ∘ (Subtype.val : I → Fin 8 × Bool)) (fun _ : Fin 4 => ⟨0,0⟩)) = fun _ => ⟨0,0⟩ := by
      funext j
      rcases j with j | j
      · rcases j with ⟨⟨i,s⟩,hj⟩
        cases s <;> rfl
      · rfl
    rw [hk] at h
    exact h
  rw [hφ]
  exact (indexedCipherColumn_tensorPad π k out (cnotResourcePlain split tr c) a b).trans
    (controlledResourceCipher_indexed split tr π p q out c a b).symm

/-- The originally prepared resource at one native use group, with
exactly the original physical keys on each supplied endpoint. -/
noncomputable def nativeUseOriginalCipherResource (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) : (g : NativeUseGroup) → g.resources v split tr → ℂ
  | .hadamard h, x => encryptedHadamardResource v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h)) x.1 x.2
  | .controlled g, x =>
    let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
      (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
    controlledResourceCipher split tr π q.1 q.2 (fun j => originalNativeUseKeys p (useControlledEndpoint g j))
      (useDecodedBit b.2.2 g) x.1 x.2
  | .direct _, _ => 1

/-- Padding the canonical clear loaded resource gives exactly its
original individually padded H pair or selected CNOT bank. -/
theorem nativeUseResourcePadMatrix_mulVec_clear (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (g : NativeUseGroup) :
    nativeUseResourcePadMatrix v split tr π p g *ᵥ nativeUseClearResource v split tr b g =
      nativeUseOriginalCipherResource v split tr π p b g := by
  funext x
  cases g with
  | hadamard h =>
    exact packetPairPad_hadamardResource v π (originalNativeUseAux p |>.1 h)
      (originalNativeUseKeys p (useHadamardEndpoint h)) x.1 x.2
  | controlled g =>
    let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
      (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
    exact packetBankPad_controlledResource split tr π q.1 q.2
      (fun j => originalNativeUseKeys p (useControlledEndpoint g j)) (useDecodedBit b.2.2 g) x.1 x.2
  | direct r =>
    simp only [nativeUseResourcePadMatrix.eq_3,nativeUseClearResource.eq_3,
      nativeUseOriginalCipherResource.eq_3,Matrix.one_mulVec]

/-- The product of still-unopened original native resources when each
original endpoint carries its own original physical frame. -/
noncomputable def nativeUseOriginalCipherResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) :
    (s h : ℕ) → NativeUseResourceTail v split tr s h → ℂ
  | _, 0, _ => 1
  | s, h+1, x => nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup s) x.1 *
    nativeUseOriginalCipherResourceTail v split tr π p b (s+1) h x.2

/-- A tensor matrix acts separately on a product of two local columns. -/
theorem tensorColumn_mulVec {A B : Type*} [Fintype A] [Fintype B]
    (F : Matrix A A ℂ) (G : Matrix B B ℂ) (a : A → ℂ) (b : B → ℂ) (x : A) (y : B) :
    ((F ⊗ₖ G) *ᵥ (fun z => a z.1 * b z.2)) (x,y) = (F *ᵥ a) x * (G *ᵥ b) y := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

/-- Pad the full originally loaded resource suffix without touching the
working operands. Each scheduled original group uses its own endpoint keys. -/
theorem nativeUseResourceTailPadMatrix_mulVec_clear (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (s h : ℕ) :
    nativeUseResourceTailPadMatrix v split tr π p s h *ᵥ nativeUseClearResourceTail v split tr b s h =
      nativeUseOriginalCipherResourceTail v split tr π p b s h := by
  induction h generalizing s with
  | zero =>
    rw [nativeUseResourceTailPadMatrix.eq_1,Matrix.one_mulVec]
    rfl
  | succ h ih =>
    funext x
    let F := nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s)
    let G := nativeUseResourceTailPadMatrix v split tr π p (s+1) h
    let a := nativeUseClearResource v split tr b (nativeUseLayerGroup s)
    let g := nativeUseClearResourceTail v split tr b (s+1) h
    change ((F ⊗ₖ G) *ᵥ (fun z => a z.1 * g z.2)) (x.1,x.2) = _
    refine (tensorColumn_mulVec F G a g x.1 x.2).trans ?_
    change (nativeUseResourcePadMatrix v split tr π p (nativeUseLayerGroup s) *ᵥ a) x.1 *
      (G *ᵥ g) x.2 = _
    have hHead := nativeUseResourcePadMatrix_mulVec_clear v split tr π p b (nativeUseLayerGroup s)
    have hTail := ih (s+1)
    change (F *ᵥ a) x.1 * (G *ᵥ g) x.2 = _
    exact congrArg₂ (· * ·) (congrFun hHead x.1) (congrFun hTail x.2)

end QSampVerif.CCZInjection
