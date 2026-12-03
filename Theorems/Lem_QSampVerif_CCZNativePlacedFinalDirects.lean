import Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev DirectWord (v : ℕ) := Fin (3 * 7^v) → ZMod 2

set_option backward.isDefEq.respectTransparency false in
/-- The original first Z read after its literal routing is the matching
logical projection on the addressed trailing ciphertext packet. -/
theorem nativeUseSecondDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (φ : Qubits 5 → NativeUseCutSpectators v split tr 5 Ref → ℂ)
    (w : DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .z v π b.2.2.2.1)
    (he : ((MeasurementBasis.z).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (5 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .z e).1
    let gain := if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 5 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (5 : Fin 10).succ Ref =>
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast .z b.2.2.2.1 φ) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 5 (Or.inr (Or.inl rfl)) b]
  let R := NativeUseCutSpectators v split tr 5 Ref
  let E := nativeUseCutLoadEquiv v split tr 5 Ref
  let ψ (x : NativeUseRegister v split tr (5 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
  let χ (x : RegisterBasis v 5 × R) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  let y := w + (directWordPad v .z e).1
  have hPrep : (nativeUseCutPreludeMatrix v split tr 5 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  change (nativeUsePlacedClearPrepare v split tr π 5 *ᵥ ψ) (y,x) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 4 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalDirectRead_clear_rows v .z π P)
  refine hRead.symm.trans ((nativeLastRead_loadedSlice_lowWeight v 4 .z π φ w b.2.2.2.1 e hW he x.1 x.2).trans ?_)
  split <;> simp


set_option backward.isDefEq.respectTransparency false in
/-- The original final Z read after its literal routing is the matching
logical projection on the addressed trailing ciphertext packet. -/
theorem nativeUseThirdDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v))
    (φ : Qubits 4 → NativeUseCutSpectators v split tr 7 Ref → ℂ)
    (w : DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .z v π b.2.2.2.2)
    (he : ((MeasurementBasis.z).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (7 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .z e).1
    let gain := if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 7 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (7 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalReadLast .z b.2.2.2.2 φ) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 7 (Or.inr (Or.inr rfl)) b]
  let R := NativeUseCutSpectators v split tr 7 Ref
  let E := nativeUseCutLoadEquiv v split tr 7 Ref
  let ψ (x : NativeUseRegister v split tr (7 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
  let χ (x : RegisterBasis v 4 × R) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2
  let y := w + (directWordPad v .z e).1
  have hPrep : (nativeUseCutPreludeMatrix v split tr 7 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  change (nativeUsePlacedClearPrepare v split tr π 7 *ᵥ ψ) (y,x) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 3 R
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,x)) (preparePhysicalDirectRead_clear_rows v .z π P)
  refine hRead.symm.trans ((nativeLastRead_loadedSlice_lowWeight v 3 .z π φ w b.2.2.2.2 e hW he x.1 x.2).trans ?_)
  split <;> simp


end QSampVerif.CCZInjection
