import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev S (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ref : Type*) := NativeUseCutSpectators v split tr 0 Ref

private abbrev OneBellWord (v : ℕ) := Fin (1 * (3 * 7^v + 3 * 7^v)) → ZMod 2

private theorem encodeRegister_spectator_mul {Ref : Type*} (v n : ℕ)
    (φ : Qubits n → Ref → ℂ) (f : Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun d t => φ d t * f t) a r =
      encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r * f r := by
  simp only [encodeRegister, Finset.sum_mul, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- At the first original native cut, the literal address routing and both
physical prelude CNOTs compose with the low-weight loaded H rule. The
remaining unopened resources and private state stay in the reference. -/
theorem nativeUseFirstHadamard_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → S v split tr Ref → ℂ)
    (w : OneBellWord v) (b : BellLabel) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v)
    (a : RegisterBasis v 6) (r : S v split tr Ref) :
    let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ b.1 b.2)
    (nativeUsePlacedClearPrepare v split tr π 0 *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd b *
          encodeRegister v 6 (Equiv.refl _) key (logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)) a r
      else 0 := by
  dsimp only
  let R := S v split tr Ref
  let A := NativeUseResourceTail v split tr (0 : Fin 10) (10-(0 : Fin 10).val) ×
    (RegisterBasis v (nativeUseLowerCount (0 : Fin 10).castSucc) × Ref)
  let proj (x : A) : R := (x.1.2,x.2)
  let res (x : A) : ℂ := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1.1 x.1.1.2
  let φ₀ (d : Qubits 6) (t : A) := φ d (proj t) * res t
  let φ₁ : Qubits 6 → R → ℂ := nativeUseClearLogicalPrelude 0 φ
  let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (proj x.2) * res x.2
  let E := nativeUseCutLoadEquiv v split tr 0 Ref
  let W₀ := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 0
  have hSrc : ψ = (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) := by
    funext x
    exact (encodeRegister_spectator_mul v 6 (fun d t => φ d (proj t)) res x.1 x.2).symm
  have hPrep : (W₀ *ᵥ ψ) ∘ E.symm = fun x : LoadedHadamardBasis v 6 R =>
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2 := by
    rw [hSrc]
    have hRun := nativeUseCutPreludeMatrix_encoded v split tr 0 φ₀
    change W₀ *ᵥ (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) = _ at hRun
    rw [hRun]
    funext x
    change encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseClearLogicalPrelude 0 φ₀)
      ((E.symm x).1) ((E.symm x).2) = _
    have hφ : nativeUseClearLogicalPrelude (0 : Fin 10) φ₀ = fun d t => φ₁ d (proj t) * res t := rfl
    rw [hφ]
    exact encodeRegister_spectator_mul v 6 (fun d t => φ₁ d (proj t)) res (E.symm x).1 (E.symm x).2
  change (nativeUsePlacedClearPrepare v split tr π 0 *ᵥ ψ) (_,_) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 6 5 R
  let χ (x : LoadedHadamardBasis v 6 R) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.2.1 x.2.2 *
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,(a,r))) (preparePhysicalBellRead_clear_rows v 1 π P)
  exact hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 6 π 5 φ₁ w b e f hW he hf a r)

private theorem packetBankPadMatrix_clear {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨0,0⟩) = 1 := by
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private theorem firstFrame_matrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 0 =
      packetBankPadMatrix (Equiv.refl _) (Function.update (fun _ : Fin 6 => ⟨0,0⟩) 5
        (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)) ⊗ₖ
          (1 : Matrix (S v split tr Ref) (S v split tr Ref) ℂ) := by
  let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)
  let f : Fin 6 → Bool × Bool := nativeUseWorkingFrame split tr b 0
  have hF (j : Fin 6) : f j = if j = 5 then b.1 0 else (false,false) := by
    change (if j.val = 5 then b.1 0 else (false,false)) = _
    have h : j.val = 5 ↔ j = (5 : Fin 6) :=
      ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
    rw [if_congr h rfl rfl]
  have hz : (dataMask (ι := Fin (7^v)) false) = 0 := by funext x; simp [dataMask]
  have hWork : (fun j : Fin 6 => (⟨dataMask (f j).1,dataMask (f j).2⟩ : Pad (Positions v))) = key := by
    funext j
    rw [hF]
    by_cases hj : j = 5
    · subst j
      simp [key, absorbLogicalFrame, logicalPhysicalMask]
    · simp [hj, key, hz]
  change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 6 => ⟨dataMask (f j).1,dataMask (f j).2⟩) ⊗ₖ
      ((1 : Matrix (NativeUseResourceTail v split tr 1 9) (NativeUseResourceTail v split tr 1 9) ℂ) ⊗ₖ
        (packetBankPadMatrix (I := Fin 0) (Equiv.refl _) (fun _ => ⟨dataMask false,dataMask false⟩) ⊗ₖ
          (1 : Matrix Ref Ref ℂ))) = packetBankPadMatrix (Equiv.refl _) key ⊗ₖ
            (1 : Matrix (S v split tr Ref) (S v split tr Ref) ℂ)
  rw [hWork, hz, packetBankPadMatrix_clear, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  rfl

private theorem measuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (y : Fin m → ZMod 2) (φ : ((Fin m → ZMod 2) × A) → ℂ) (a : A) :
    (measuredWordSlice y *ᵥ φ) a = φ (y,a) := by
  change (∑ x : (Fin m → ZMod 2) × A, (if x.1 = y ∧ x.2 = a then (1 : ℂ) else 0) * φ x) = _
  rw [Finset.sum_eq_single (y,a)]
  · simp
  · intro x _ hx
    have he : ¬ (x.1 = y ∧ x.2 = a) := fun h => hx (Prod.ext h.1 h.2)
    simp [he]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- The first cut of the actual decoded replay removes the physical output
pad. Its surviving state is clear after the prescribed H and two CNOTs,
with all unconsumed auxiliary resources and private coordinates retained. -/
theorem nativeUseFirstHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → S v split tr Ref → ℂ)
    (w : OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 0))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 0) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 0 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (0 : Fin 10).succ Ref =>
        encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)) x.1 x.2) := by
  dsimp only
  let key : RegisterKeys v 6 := Function.update (fun _ => ⟨0,0⟩) 5
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 0).1 (b.1 0).2)
  let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 0) else 0
  let τ : Qubits 6 → S v split tr Ref → ℂ := logicalHadamardAt 5 (nativeUseClearLogicalPrelude 0 φ)
  let frame := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 0
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π 0 b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π 0
  let m := (nativeUseLayerGroup (0 : Fin 10)).width v
  let T := measuredWordSlice (m := m) (A := NativeUseRegister v split tr (0 : Fin 10).succ Ref) y
  have hAmp : T *ᵥ (C *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (0 : Fin 10).succ Ref =>
        encodeRegister v 6 (Equiv.refl _) key τ x.1 x.2) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from measuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    have h := nativeUseFirstHadamard_clearSlice v split tr π φ w (b.1 0) e f hW he hf x.1 x.2
    change (C *ᵥ ψ) (y,x) = _ at h
    rw [h]
    unfold gain
    split <;> simp [key, τ, raw, y]
  change T *ᵥ (U *ᵥ ψ) = gain • _
  have hSlice : T * U = frameᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π 0 b y
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (frameᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = frameᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = gain • _ := by
      rw [hAmp, Matrix.mulVec_smul]
      apply congrArg (gain • ·)
      unfold frame
      rw [firstFrame_matrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      exact packetBankPadMatrix_adj_tensor_decodeFrame v 6 (Equiv.refl _) key τ

end QSampVerif.CCZInjection
