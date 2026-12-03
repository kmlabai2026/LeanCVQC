import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices
import Theorems.Lem_QSampVerif_CCZNativeTerminalPad

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private theorem flattenPacketBank_matrix {I J : Type*} [Fintype I] [Fintype J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → J → Pad (Positions v))
    (a b : I → J → Report v) :
    (∏ i, packetBankPadMatrix π (p i) (a i) (b i)) =
      packetBankPadMatrix π (fun ij : I × J => p ij.1 ij.2) (fun ij => a ij.1 ij.2) (fun ij => b ij.1 ij.2) := by
  let f (i : I) := fun (j : J) => rawZIndex π (p i j) (a i j)
  have he : (∀ i, b i = f i) ↔ (fun ij : I × J => b ij.1 ij.2) = (fun ij => f ij.1 ij.2) := by
    constructor
    · intro h
      exact funext fun ij => congrFun (h ij.1) ij.2
    · intro h i
      exact funext fun j => congrFun h (i,j)
  simp only [packetBankPadMatrix, Matrix.of_apply]
  change (∏ i, if b i = f i then ∏ j,
    PauliBinary.sign ((p i j).z ⬝ᵥ (a i j + (p i j).x)) else 0) =
      if (fun ij : I × J => b ij.1 ij.2) = (fun ij => f ij.1 ij.2) then _
      else 0
  by_cases h : ∀ i, b i = f i
  · simp only [h, if_true, Fintype.prod_prod_type]
  · rw [if_neg (he.not.mp h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

set_option backward.isDefEq.respectTransparency false in
private theorem finalWorkingKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (i : Fin 14) (j : Fin 3) :
    nativeUseBoundaryWorkingKeys split tr π (p i) (b i) (Fin.last 10) j =
      padComponents (Positions v) ((originalUseSuffixPadEquiv split tr π b p).1 i j) := by
  have he : Fin.ofNat 6 j.val = j.castAdd 3 := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  let T := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  calc
    _ = nativeUseBoundaryKeys split tr π (b i) (originalNativeUseKeys (p i)) 10
        (useWire (Fin.ofNat 6 j.val)) := rfl
    _ = T (useWire (Fin.ofNat 6 j.val)) :=
      congrFun (nativeUseBoundaryKeys_last split tr π (b i) (originalNativeUseKeys (p i))) _
    _ = T (useWire (j.castAdd 3)) := congrArg (T ∘ useWire) he
    _ = _ := (originalUseSuffixPadEquiv_retained_key split tr π b p i j).symm

set_option backward.isDefEq.respectTransparency false in
private theorem finalRetiredKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (i : Fin 14) (j : Fin 6) :
    nativeUseBoundaryLowerKeys split tr π (p i) (b i) (Fin.last 10) j =
      nativeUseRetiredPacketPad v (originalUseSuffixPadEquiv split tr π b p).2.2 (i,j) := by
  let z : Fin 3 × Fin 2 := finProdFinEquiv.symm j
  have he : nativeUseLowerSlot (s := Fin.last 10) tr j =
      useControlledEndpoint z.1 (tr.symm (true,z.2)) := by
    fin_cases j <;> rfl
  let T := useKeyTrajectory split tr π (b i).1 (b i).2.1 (b i).2.2 (originalNativeUseKeys (p i))
  calc
    _ = nativeUseBoundaryKeys split tr π (b i) (originalNativeUseKeys (p i)) 10
        (nativeUseLowerSlot (s := Fin.last 10) tr j) := rfl
    _ = T (nativeUseLowerSlot (s := Fin.last 10) tr j) :=
      congrFun (nativeUseBoundaryKeys_last split tr π (b i) (originalNativeUseKeys (p i))) _
    _ = T (useControlledEndpoint z.1 (tr.symm (true,z.2))) := congrArg T he
    _ = _ := (originalUseSuffixPadEquiv_retired_key split tr π b p i z.1 z.2).symm

private theorem nativeUseResourceTailPadMatrix_zero_entry {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (s h : ℕ) (hz : h = 0)
    (x y : NativeUseResourceTail v split tr s h) :
    nativeUseResourceTailPadMatrix v split tr π p s h x y = 1 := by
  subst h
  rw [nativeUseResourceTailPadMatrix.eq_1]
  have hf : x = y := Subsingleton.elim (α := Unit) x y
  simp only [Matrix.one_apply, hf, if_true]

private theorem nativeUseBoundaryPadMatrix_final_entry {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (s : Fin 11) (hs : s = Fin.last 10)
    (a c : NativeUseRegister v split tr s Unit) :
    let E := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit) hs)
    let pa := nativeUseBoundaryWorkingKeys split tr π p b (Fin.last 10)
    let pc := nativeUseBoundaryLowerKeys split tr π p b (Fin.last 10)
    nativeUseBoundaryPadMatrix v split tr π p b s (1 : Matrix Unit Unit ℂ) a c =
      packetBankPadMatrix π pa (E a).1 (E c).1 * packetBankPadMatrix π pc (E a).2.2.1 (E c).2.2.1 := by
  subst s
  have h := nativeUseResourceTailPadMatrix_zero_entry split tr π p (Fin.last 10)
    (10 - (Fin.last 10 : ℕ)) (by simp) a.2.1 c.2.1
  have hRef : a.2.2.2 = c.2.2.2 := Subsingleton.elim _ _
  simp only [nativeUseBoundaryPadMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, hRef,
    if_true, mul_one, h, one_mul]
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2048 in
/-- The actual boundary encryption at the end of the fourteen invocations is
precisely the independent retained and retired pad operator of the replay. -/
theorem nativeUseLayerOriginalPadMatrix_terminal {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v) :
    let q := originalUseSuffixPadEquiv split tr π b p
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b (14*10) =
      nativeUseLayerTerminalPadMatrix v split tr π q.1 q.2.2 := by
  let q := originalUseSuffixPadEquiv split tr π b p
  ext x y
  let A (i : Fin 14) := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit)
    (nativeUseLayerStage_terminal i)) (x.1 i)
  let B (i : Fin 14) := Equiv.cast (congrArg (fun t => NativeUseRegister v split tr t Unit)
    (nativeUseLayerStage_terminal i)) (y.1 i)
  let l (i : Fin 14) (j : Fin 3) := padComponents (Positions v) (q.1 i j)
  let d (i : Fin 14) (j : Fin 6) := nativeUseRetiredPacketPad v q.2.2 (i,j)
  have entry (i : Fin 14) :
      nativeUseBoundaryPadMatrix v split tr π (p i) (b i) (nativeUseLayerStage (14*10) i)
        (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i) =
      packetBankPadMatrix π (l i) (A i).1 (B i).1 *
        packetBankPadMatrix π (d i) (A i).2.2.1 (B i).2.2.1 := by
    rw [nativeUseBoundaryPadMatrix_final_entry split tr π (b i) (p i) _ (nativeUseLayerStage_terminal i)]
    rw [show nativeUseBoundaryWorkingKeys split tr π (p i) (b i) (Fin.last 10) = l i
      from funext (finalWorkingKey_eq split tr π b p i)]
    rw [show nativeUseBoundaryLowerKeys split tr π (p i) (b i) (Fin.last 10) = d i
      from funext (finalRetiredKey_eq split tr π b p i)]
    rfl
  change ((∏ i, nativeUseBoundaryPadMatrix _ _ _ _ _ _ _ (1 : Matrix Unit Unit ℂ) (x.1 i) (y.1 i)) *
      (1 : Matrix Ref Ref ℂ) x.2 y.2) = _
  simp_rw [entry]
  rw [Finset.prod_mul_distrib]
  rw [flattenPacketBank_matrix π l (fun i => (A i).1) (fun i => (B i).1)]
  rw [flattenPacketBank_matrix π d (fun i => (A i).2.2.1) (fun i => (B i).2.2.1)]
  unfold nativeUseLayerTerminalPadMatrix
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [mul_assoc]
  rfl

end QSampVerif.CCZInjection
