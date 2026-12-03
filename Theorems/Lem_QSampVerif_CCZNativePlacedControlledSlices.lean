import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeLowWeightControlledSlice

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation GardenHose
open scoped Matrix Classical

private abbrev ControlledWord (v : ℕ) := Fin (8 * (3 * 7^v + 3 * 7^v)) → ZMod 2

/-- The retired lower packet bank has the previous packets in chronological
order followed by precisely the two newly retired packets. -/
def splitRetiredPackets (v n : ℕ) : (RegisterBasis v n × RegisterBasis v 2) ≃ RegisterBasis v (n+2) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Report v)))

set_option backward.isDefEq.respectTransparency false in
/-- The first addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseFirstControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 3 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 0))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let c := useDecodedBit b.2.2 0
    let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 0).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 3 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 0) xy.2 *
          encodeRegister v 5 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 0))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 3 Ref
  let E := nativeUseCutLoadEquiv v split tr 3 Ref
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let c := useDecodedBit b.2.2 0
  let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 5) split tr R) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 3 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 3 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 0).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 5 π select split tr c φ w (b.2.1 0)
    e f hW he hf out.1 xy.2 r)


set_option backward.isDefEq.respectTransparency false in
/-- The second addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseSecondControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 4 → NativeUseCutSpectators v split tr 6 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 1))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let c := useDecodedBit b.2.2 1
    let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 2).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 6 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 1) xy.2 *
          encodeRegister v 4 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 1))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 6 Ref
  let E := nativeUseCutLoadEquiv v split tr 6 Ref
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let c := useDecodedBit b.2.2 1
  let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 4) split tr R) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 6 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 6 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 2).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 4 π select split tr c φ w (b.2.1 1)
    e f hW he hf out.1 xy.2 r)


set_option backward.isDefEq.respectTransparency false in
/-- The third addressed controlled read in the actual replay keeps the past
retired packets untouched, and leaves the new lower two packets with their
original output words alongside the framed working data. -/
theorem nativeUseThirdControlled_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 8 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 2))
    (he : ∀ i, ((MeasurementBasis.x).flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, ((MeasurementBasis.z).flipSupport (f i)).card < 3 ^ v)
    (out : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let c := useDecodedBit b.2.2 2
    let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let xy := (splitRetiredPackets v 4).symm out.2.2.1
    (nativeUsePlacedClearPrepare v split tr π 8 *ᵥ ψ) (y,out) =
      if bellPairHistoryPasses v 8 π e f then
        controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c rd (b.2.1 2) xy.2 *
          encodeRegister v 3 (Equiv.refl _)
            (controlledRegisterKeys select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 2))
            (if c then logicalCNOTAt select φ else φ) out.1 (out.2.1,xy.1,out.2.2.2)
      else 0 := by
  dsimp only
  let R := NativeUseCutSpectators v split tr 8 Ref
  let E := nativeUseCutLoadEquiv v split tr 8 Ref
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let c := useDecodedBit b.2.2 2
  let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let χ (x : LoadedControlledBasis v (n := 3) split tr R) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.2.1 x.2.2 *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.1.1 x.1.2
  let y := w + bellPacketFaultWord v 8 e f
  have hPrep : (nativeUseCutPreludeMatrix v split tr 8 *ᵥ ψ) ∘ E.symm = χ := by
    rw [nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 8 *ᵥ ψ) (y,out) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := loadedControlledPreparation v select split tr R
  let xy := (splitRetiredPackets v 4).symm out.2.2.1
  let r : R := (out.2.1,xy.1,out.2.2.2)
  let s := (loadedControlledOutputEquiv v select tr R).symm (xy.2,out.1,r)
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,s)) (preparePhysicalBellRead_clear_rows v 8 π P)
  exact hRead.symm.trans (loadedControlled_nativeSlice_lowWeight v 3 π select split tr c φ w (b.2.1 2)
    e f hW he hf out.1 xy.2 r)


end QSampVerif.CCZInjection
