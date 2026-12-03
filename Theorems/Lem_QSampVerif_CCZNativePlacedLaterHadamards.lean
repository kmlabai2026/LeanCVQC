import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeLowWeightHadamardSlice
import Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev OneBellWord (v : ℕ) := Fin (1 * (3 * 7^v + 3 * 7^v)) → ZMod 2
private abbrev BitsAt (s : Fin 10) := Qubits (nativeUseWorkingCount s.succ)
private abbrev AfterRef (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (Ref : Type*) :=
  NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)) × (RegisterBasis v (nativeUseLowerCount s.succ) × Ref)

private theorem zeroFramePacketBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨dataMask false,dataMask false⟩) = 1 := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  ext a b
  simp only [hz, packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

private theorem workingFrame_correctedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord)
    (y : Fin ((nativeUseLayerGroup s).width v) → ZMod 2)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (gain : ℂ) (τ : BitsAt s → AfterRef v split tr s Ref → ℂ)
    (hLower : nativeUseLowerFrame split tr b s = fun _ => (false,false))
    (hClear : ∀ x : NativeUseRegister v split tr s.succ Ref,
      (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (y,x) =
        gain * encodeRegister v (nativeUseWorkingCount s.succ) (Equiv.refl _)
          (fun j => ⟨dataMask (nativeUseWorkingFrame split tr b s j).1,dataMask (nativeUseWorkingFrame split tr b s j).2⟩)
          τ x.1 x.2) :
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr s.succ Ref =>
        encodeRegister v (nativeUseWorkingCount s.succ) (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 x.2) := by
  let n := nativeUseWorkingCount s.succ
  let R := AfterRef v split tr s Ref
  let k : RegisterKeys v n := fun j =>
    ⟨dataMask (nativeUseWorkingFrame split tr b s j).1,dataMask (nativeUseWorkingFrame split tr b s j).2⟩
  let frame := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  have hFrame : frame = packetBankPadMatrix (Equiv.refl _) k ⊗ₖ (1 : Matrix R R ℂ) := by
    unfold frame nativeUseOutputFrameMatrix
    rw [hLower]
    change packetBankPadMatrix (Equiv.refl _) k ⊗ₖ
      ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
        (packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseLowerCount s.succ) =>
          ⟨dataMask false,dataMask false⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [zeroFramePacketBank, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hAmp : T *ᵥ (C *ᵥ ψ) = gain • (fun x : NativeUseRegister v split tr s.succ Ref =>
      encodeRegister v n (Equiv.refl _) k τ x.1 x.2) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from nativeMeasuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    exact hClear x
  have hSlice : T * U = frameᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π s b y
  change T *ᵥ (U *ᵥ ψ) = _
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (frameᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = frameᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = _ := by
      rw [hAmp, Matrix.mulVec_smul]
      apply congrArg (gain • ·)
      rw [hFrame, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      exact packetBankPadMatrix_adj_tensor_decodeFrame v n (Equiv.refl _) k τ

private theorem oneHadamardFrame_keys (v n : ℕ) (i : Fin n) (label : BellLabel)
    (f : Fin n → Bool × Bool) (hF : ∀ j, f j = if j = i then label else (false,false)) :
    (fun j : Fin n => (⟨dataMask (f j).1,dataMask (f j).2⟩ : Pad (Positions v))) =
      Function.update (fun _ => ⟨0,0⟩) i (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2) := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext x; simp [dataMask]
  funext j
  rw [hF]
  by_cases hj : j = i
  · subst j
    simp [absorbLogicalFrame, logicalPhysicalMask]
  · simp [hj, hz]

private theorem hadamardFrameKeys_middlePauli {Ref : Type*} (v : ℕ) (label : BellLabel) (c : Bool)
    (φ : Qubits 5 → Ref → ℂ) (a : RegisterBasis v 5) (r : Ref) :
    let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2)
    let k' := Function.update k 2 (⟨dataMask false,dataMask c⟩ : Pad (Positions v))
    encodeRegister v 5 (Equiv.refl _) k φ a r =
      encodeRegister v 5 (Equiv.refl _) k' (logicalFrameAt 2 false c φ) a r := by
  dsimp only
  let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
      (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ label.1 label.2)
  have hk : k 2 = ⟨0,0⟩ := Function.update_of_ne (by decide) _ _
  have h := encodeRegister_frameUpdate (Equiv.refl _) k 2 false c rfl φ a r
  simp only [hk, zero_dotProduct, PauliBinary.sign_zero, one_mul, absorbLogicalFrame, zero_add,
    logicalPhysicalMask] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The second loaded H cut returns the clear encoded working register with
the prescribed logical gate. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseSecondHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 2 Ref → ℂ)
    (w : OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 1))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (2 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 1) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 2 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (2 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalHadamardAt 1 φ) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 2 Ref
  let E := nativeUseCutLoadEquiv v split tr 2 Ref
  let ψ (x : NativeUseRegister v split tr (2 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 5 R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 1) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 2 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 2 b *ᵥ ψ) = gain • _
  refine workingFrame_correctedSlice v split tr π 2 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 5 1 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 5 π 1 φ w (b.1 1) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 5 (Equiv.refl _) (fun j : Fin 5 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 2 j).1,
          dataMask (nativeUseWorkingFrame split tr b 2 j).2⟩) (logicalHadamardAt 1 φ) x.1 x.2
  let F : Fin 5 → Bool × Bool := nativeUseWorkingFrame split tr b 2
  have hF (j : Fin 5) : F j = if j = 1 then b.1 1 else (false,false) := by
    change (if j.val = 1 then b.1 1 else (false,false)) = _
    have h : j.val = 1 ↔ j = (1 : Fin 5) := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    rw [if_congr h rfl rfl]
  unfold gain
  rw [oneHadamardFrame_keys v 5 1 (b.1 1) F hF]
  exact hAmp.trans (by split <;> simp [raw,y])

set_option backward.isDefEq.respectTransparency false in
/-- The third loaded H cut returns the clear encoded working register with
the prescribed logical gate and its following verifier Z correction. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseThirdHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 4 Ref → ℂ)
    (w : OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 2))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (4 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 2) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 4 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (4 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalFrameAt 2 false (useDecodedBit b.2.2 0) (logicalHadamardAt 1 φ)) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 4 Ref
  let E := nativeUseCutLoadEquiv v split tr 4 Ref
  let ψ (x : NativeUseRegister v split tr (4 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 5 R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 2) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 4 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 4 b *ᵥ ψ) = gain • _
  refine workingFrame_correctedSlice v split tr π 4 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 5 1 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 5 π 1 φ w (b.1 2) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 5 (Equiv.refl _) (fun j : Fin 5 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 4 j).1,
          dataMask (nativeUseWorkingFrame split tr b 4 j).2⟩) (logicalFrameAt 2 false (useDecodedBit b.2.2 0) (logicalHadamardAt 1 φ)) x.1 x.2
  let k : RegisterKeys v 5 := Function.update (fun _ => ⟨0,0⟩) 1
    (absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ (b.1 2).1 (b.1 2).2)
  let c := useDecodedBit b.2.2 0
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  have hKeys : (fun j : Fin 5 => (⟨dataMask (nativeUseWorkingFrame split tr b 4 j).1,
      dataMask (nativeUseWorkingFrame split tr b 4 j).2⟩ : Pad (Positions v))) =
      Function.update k 2 (⟨dataMask false,dataMask c⟩ : Pad (Positions v)) := by
    funext j
    fin_cases j <;> simp [nativeUseWorkingFrame,k, c, absorbLogicalFrame, logicalPhysicalMask, hz]
  have hShift := hadamardFrameKeys_middlePauli v (b.1 2) c (logicalHadamardAt 1 φ) x.1 x.2
  unfold gain
  rw [hKeys, ← hShift]
  exact hAmp.trans (by split <;> simp [raw,y])

set_option backward.isDefEq.respectTransparency false in
/-- The fourth loaded H cut returns the clear encoded working register with
the prescribed logical gate. The raw scalar is independent of the
working state and of every retained reference coordinate. -/
theorem nativeUseFourthHadamard_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 9 Ref → ℂ)
    (w : OneBellWord v) (b : UseDecodedRecord) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b.1 3))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (9 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π,raw.2 ∘ π)
    let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ rd (b.1 3) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 9 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (9 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalHadamardAt 2 φ) x.1 x.2) := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 9 Ref
  let E := nativeUseCutLoadEquiv v split tr 9 Ref
  let ψ (x : NativeUseRegister v split tr (9 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedHadamardBasis v 3 R) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let gain := if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 3) else 0
  have hPrep : (nativeUseCutPreludeMatrix v split tr 9 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 9 b *ᵥ ψ) = gain • _
  refine workingFrame_correctedSlice v split tr π 9 b y ψ gain _ rfl ?_
  intro x
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedHadamardPreparation v 3 2 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalBellRead_clear_rows v 1 π P)
  have hAmp := hRead.symm.trans (loadedHadamard_nativeSlice_lowWeight v 3 π 2 φ w (b.1 3) e f hW he hf x.1 x.2)
  change (preparePhysicalBellRead v 1 (Equiv.refl _) P *ᵥ χ) (bellClearWordEquiv v 1 π y,x) =
      gain * encodeRegister v 3 (Equiv.refl _) (fun j : Fin 3 =>
        ⟨dataMask (nativeUseWorkingFrame split tr b 9 j).1,
          dataMask (nativeUseWorkingFrame split tr b 9 j).2⟩) (logicalHadamardAt 2 φ) x.1 x.2
  let F : Fin 3 → Bool × Bool := nativeUseWorkingFrame split tr b 9
  have hF (j : Fin 3) : F j = if j = 2 then b.1 3 else (false,false) := by
    change (if j.val = 2 then b.1 3 else (false,false)) = _
    have h : j.val = 2 ↔ j = (2 : Fin 3) := ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    rw [if_congr h rfl rfl]
  unfold gain
  rw [oneHadamardFrame_keys v 3 2 (b.1 3) F hF]
  exact hAmp.trans (by split <;> simp [raw,y])

end QSampVerif.CCZInjection
