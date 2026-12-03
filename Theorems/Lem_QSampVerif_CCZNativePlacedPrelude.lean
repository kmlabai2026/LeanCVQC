import Theorems.Lem_QSampVerif_CCZNativePreludePadMatrices
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem rowPermutation_eq {A : Type*} [Fintype A] [DecidableEq A]
    (e : Equiv.Perm A) :
    (1 : Matrix A A ℂ).submatrix e id = e.permMatrix ℂ := by
  apply Matrix.mulVec_injective
  funext φ
  change ((1 : Matrix A A ℂ).submatrix e (Equiv.refl A)) *ᵥ φ = _
  rw [Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec, Matrix.permMatrix_mulVec]
  rfl

private theorem permMatrix_tensor_identity {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : Equiv.Perm A) :
    Equiv.Perm.permMatrix ℂ (e.prodCongr (Equiv.refl B)) =
      e.permMatrix ℂ ⊗ₖ (1 : Matrix B B ℂ) := by
  rw [← rowPermutation_eq, ← rowPermutation_eq]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id_eq, Prod.mk.injEq]
  by_cases ha : e a = c <;> by_cases hb : b = d <;> simp [ha,hb]

private theorem nativeCNOTAtEquiv_permMatrix {v n : ℕ} (sel : Fin 2 ↪ Fin n) :
    (nativeCNOTAtEquiv (v := v) sel).permMatrix ℂ = nativeCNOTAtMatrix sel :=
  (rowPermutation_eq (nativeCNOTAtEquiv sel)).symm

private theorem physicalProdPrelude_pad_transport {A : Type*} [Fintype A] [DecidableEq A] {v n : ℕ}
    (left right : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (p : RegisterKeys v n) (T : Matrix A A ℂ) :
    let S := (nativeCNOTAtMatrix (v := v) right * nativeCNOTAtMatrix (v := v) left) ⊗ₖ (1 : Matrix A A ℂ)
    S * (packetBankPadMatrix π p ⊗ₖ T) =
      (packetBankPadMatrix π (registerCNOTKeys right (registerCNOTKeys left p)) ⊗ₖ T) * S := by
  dsimp only
  have hS : (nativeCNOTAtMatrix (v := v) right * nativeCNOTAtMatrix (v := v) left) ⊗ₖ (1 : Matrix A A ℂ) =
      (nativeCNOTAtMatrix (v := v) right ⊗ₖ (1 : Matrix A A ℂ)) *
        (nativeCNOTAtMatrix (v := v) left ⊗ₖ (1 : Matrix A A ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hS, Matrix.mul_assoc, nativeCNOTAt_padMatrix_transport_tensor, ← Matrix.mul_assoc,
    nativeCNOTAt_padMatrix_transport_tensor, Matrix.mul_assoc]

/-- The literal placed prelude, in the same source basis as the impending
native read, acts on the ciphertext before its fresh resource is loaded. -/
noncomputable def nativeUseCutPreludeMatrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (NativeUseRegister v split tr s.castSucc Ref) (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUseCutPrelude v split tr s Ref).permMatrix ℂ

/-- Physical matrix pad immediately after the prescribed prelude gates,
with the original unopened resources and retired packet pad banks intact. -/
noncomputable def nativeUsePostPreludePadMatrix {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) :
    Matrix (NativeUseRegister v split tr s.castSucc Ref) (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let k := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (nativeUseLayerGroup s)
  let work := fun j : Fin (nativeUseWorkingCount s.castSucc) => k (useWire (Fin.ofNat 6 j.val))
  packetBankPadMatrix π work ⊗ₖ
    (nativeUseResourceTailPadMatrix v split tr π p s (10-(s : ℕ)) ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b s.castSucc) ⊗ₖ T))

private theorem sixWireKeys_eq_active {v : ℕ} (k : NativeUseKeys v) :
    (fun j : Fin 6 => k (useWire (Fin.ofNat 6 j.val))) = activeUseKeys (le_refl 6) k := by
  funext j
  have he : Fin.ofNat 6 j.val = Fin.castLE (le_refl 6) j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact congrArg (k ∘ useWire) he

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original boundary pad passes through each of the actual prelude
gates and yields exactly the verifier keys at the raw read. -/
theorem nativeUseCutPreludeMatrix_pad_transport {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) :
    let S := nativeUseCutPreludeMatrix (Ref := Ref) v split tr s
    let Q₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let Q₁ := nativeUsePostPreludePadMatrix v split tr π p b s T
    S * Q₀ = Q₁ * S := by
  let K := nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p)
  have hKey := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
  dsimp only [nativeUseBoundaryPadMatrix, nativeUsePostPreludePadMatrix]
  rw [hKey]
  fin_cases s <;> dsimp only
  · let L := useAddressPair (0 : Fin 6) 3 (by decide)
    let R := useAddressPair (1 : Fin 6) 4 (by decide)
    let A := activeUseKeys (n := 6) (le_refl 6) (K 0)
    let Y := nativeUseResourceTailPadMatrix v split tr π p 0 10 ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) ⊗ₖ T)
    let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 0
    have hOrd : nativeUseCutPrelude v split tr 0 Ref =
        ((nativeCNOTAtEquiv (v := v) R).trans (nativeCNOTAtEquiv (v := v) L)).prodCongr (Equiv.refl _) := rfl
    have hM (e f : Equiv.Perm (RegisterBasis v 6)) :
        Equiv.Perm.permMatrix ℂ (e.trans f) = e.permMatrix ℂ * f.permMatrix ℂ :=
      Matrix.permMatrix_mul f e
    have hV : V = (nativeCNOTAtMatrix (v := v) R * nativeCNOTAtMatrix (v := v) L) ⊗ₖ
        (1 : Matrix _ _ ℂ) := by
      dsimp only [V, nativeUseCutPreludeMatrix]
      rw [hOrd, permMatrix_tensor_identity, hM, nativeCNOTAtEquiv_permMatrix, nativeCNOTAtEquiv_permMatrix]
    have he₁ : (fun j : Fin 6 => K 0 (useWire (Fin.ofNat 6 j.val))) = A := sixWireKeys_eq_active _
    have he₂ : (fun j : Fin 6 => nativeUsePreludeKeys 0 (K 0) (useWire (Fin.ofNat 6 j.val))) =
        registerCNOTKeys R (registerCNOTKeys L A) := by
      rw [sixWireKeys_eq_active]
      change activeUseKeys (le_refl 6) (useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) (K 0))) = _
      have hR := activeUseKeys_cnot (le_refl 6) (1 : Fin 6) 4 (by decide) (useCNOTKeys 0 3 (by decide) (K 0))
      have hL := activeUseKeys_cnot (le_refl 6) (0 : Fin 6) 3 (by decide) (K 0)
      refine hR.trans ?_
      exact congrArg (registerCNOTKeys R) hL
    let U := RegisterBasis v 6 × (NativeUseResourceTail v split tr 0 10 ×
      (RegisterBasis v (nativeUseLowerCount 0) × Ref))
    let Vflat : Matrix U U ℂ := V
    have hvflat : Vflat = (nativeCNOTAtMatrix (v := v) R * nativeCNOTAtMatrix (v := v) L) ⊗ₖ
        (1 : Matrix _ _ ℂ) := hV
    change Vflat * (packetBankPadMatrix π (fun j : Fin 6 => K 0 (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) =
      (packetBankPadMatrix π (fun j : Fin 6 => nativeUsePreludeKeys 0 (K 0) (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) * Vflat
    rw [he₁, he₂, hvflat]
    exact physicalProdPrelude_pad_transport L R π A Y
  · let C := useAddressPair (5 : Fin 6) 2 (by decide)
    let A := activeUseKeys (n := 6) (le_refl 6) (K 1)
    let Y := nativeUseResourceTailPadMatrix v split tr π p 1 9 ⊗ₖ
      (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) ⊗ₖ T)
    let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 1
    have hOrd : nativeUseCutPrelude v split tr 1 Ref =
        (nativeCNOTAtEquiv (v := v) C).prodCongr (Equiv.refl _) := rfl
    have hV : V = nativeCNOTAtMatrix (v := v) C ⊗ₖ (1 : Matrix _ _ ℂ) := by
      dsimp only [V, nativeUseCutPreludeMatrix]
      rw [hOrd, permMatrix_tensor_identity, nativeCNOTAtEquiv_permMatrix]
    have he₁ : (fun j : Fin 6 => K 1 (useWire (Fin.ofNat 6 j.val))) = A := sixWireKeys_eq_active _
    have he₂ : (fun j : Fin 6 => nativeUsePreludeKeys 1 (K 1) (useWire (Fin.ofNat 6 j.val))) =
        registerCNOTKeys C A := by
      rw [sixWireKeys_eq_active]
      exact activeUseKeys_cnot (le_refl 6) (5 : Fin 6) 2 (by decide) (K 1)
    let U := RegisterBasis v 6 × (NativeUseResourceTail v split tr 1 9 ×
      (RegisterBasis v (nativeUseLowerCount 1) × Ref))
    let Vflat : Matrix U U ℂ := V
    have hvflat : Vflat = nativeCNOTAtMatrix (v := v) C ⊗ₖ
        (1 : Matrix _ _ ℂ) := hV
    change Vflat * (packetBankPadMatrix π (fun j : Fin 6 => K 1 (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) =
      (packetBankPadMatrix π (fun j : Fin 6 => nativeUsePreludeKeys 1 (K 1) (useWire (Fin.ofNat 6 j.val))) ⊗ₖ Y) * Vflat
    rw [he₁, he₂, hvflat]
    exact nativeCNOTAt_padMatrix_transport_tensor C π A Y
  all_goals
    change Equiv.Perm.permMatrix ℂ (Equiv.refl _) * _ = _ * Equiv.Perm.permMatrix ℂ (Equiv.refl _)
    rw [Matrix.permMatrix_refl, Matrix.one_mul, Matrix.mul_one]
    rfl

end QSampVerif.CCZInjection
