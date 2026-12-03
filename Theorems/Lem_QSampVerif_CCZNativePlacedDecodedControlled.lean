import Theorems.Lem_QSampVerif_CCZNativeRetiredControlledFrame
import Theorems.Lem_QSampVerif_CCZNativeDecodedControlledKeys
import Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private abbrev ControlledWord (v : ℕ) := Fin (8 * (3 * 7^v + 3 * 7^v)) → ZMod 2

private theorem packetBank_leftInverse {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : I → Pad (Positions v)) :
    (packetBankPadMatrix π keys)ᴴ * packetBankPadMatrix π keys = 1 :=
  mul_eq_one_comm.mp (packetBankPadMatrix_mul_conjTranspose π keys)

private theorem nativeOutputFrame_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (b : UseDecodedRecord) :
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    Fᴴ * F = 1 := by
  dsimp only
  unfold nativeUseOutputFrameMatrix
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_kronecker_one, packetBank_leftInverse]

private theorem decodedSlice_of_outputFrames {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (b : UseDecodedRecord)
    (y : Fin ((nativeUseLayerGroup s).width v) → ZMod 2)
    (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ)
    (gain : ℂ) (φ : NativeUseRegister v split tr s.succ Ref → ℂ)
    (hClear : ∀ x, (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ) (y,x) =
      gain * (nativeUseOutputFrameMatrix v split tr b s *ᵥ φ) x) :
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) = gain • φ := by
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let C := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) y
  have hAmp : T *ᵥ (C *ᵥ ψ) = gain • (F *ᵥ φ) := by
    funext x
    rw [show (T *ᵥ (C *ᵥ ψ)) x = (C *ᵥ ψ) (y,x) from nativeMeasuredWordSlice_mulVec y _ _,
      Pi.smul_apply, smul_eq_mul]
    exact hClear x
  have hSlice : T * U = Fᴴ * (T * C) :=
    nativeUsePlacedDecodedPrepare_slice (Ref := Ref) v split tr π s b y
  change T *ᵥ (U *ᵥ ψ) = _
  calc
    _ = (T * U) *ᵥ ψ := Matrix.mulVec_mulVec _ _ _
    _ = (Fᴴ * (T * C)) *ᵥ ψ := congrArg (· *ᵥ ψ) hSlice
    _ = Fᴴ *ᵥ (T *ᵥ (C *ᵥ ψ)) := by simp only [Matrix.mulVec_mulVec]
    _ = _ := by
      rw [hAmp, Matrix.mulVec_smul, Matrix.mulVec_mulVec, show Fᴴ * F = 1 from
        nativeOutputFrame_unitary (Ref := Ref) v split tr s b, Matrix.one_mulVec]

private theorem clearControl_nextX {Ref : Type*} (v n : ℕ)
    (work : RegisterKeys v n) (j : Fin n) (hzero : work j = ⟨0,0⟩) (b : Bool)
    (φ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n (Equiv.refl _) work φ a r =
      encodeRegister v n (Equiv.refl _) (Function.update work j (clearFramePad v (b,false)))
        (logicalFrameAt j b false φ) a r := by
  have h := encodeRegister_frameUpdate (Equiv.refl _) work j b false (by cases b <;> rfl) φ a r
  rw [hzero, zero_dotProduct, PauliBinary.sign_zero, one_mul, ← clearFramePad_absorb_local] at h
  exact h
where
  clearFramePad_absorb_local (x z : Bool) : clearFramePad v (x,z) =
      absorbLogicalFrame (Equiv.refl _) ⟨0,0⟩ x z := by
    simp [clearFramePad, absorbLogicalFrame, logicalPhysicalMask]

/-- The first decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets. -/
theorem nativeUseFirstControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 5 → NativeUseCutSpectators v split tr 3 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 0))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (0 : Fin 5) 1 (by decide)
    let c := useDecodedBit b.2.2 0
    let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 0) else 0
    let plain := if c then logicalCNOTAt select φ else φ
    let ω (x : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 0).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 3 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (0 : Fin 5) 1 (by decide)
  let c := useDecodedBit b.2.2 0
  let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 0) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 0)
  let work := work₀
  let lower := controlledFrameDecodedKeys v split tr b 0
  let ω (x : NativeUseRegister v split tr (3 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 0).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 3 b *ᵥ ψ) = gain • ω
  refine decodedSlice_of_outputFrames v split tr π 3 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseFirstControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 0).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (3 : Fin 10).succ (10-((3 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 3
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 0 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 5 => clearFramePad v (nativeUseWorkingFrame split tr b 3 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (0+2) => clearFramePad v (nativeUseLowerFrame split tr b 3 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseFirstControlled_workFrameKeys, nativeUseFirstControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 5 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 5 0 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 0) xy.2 *
        encodeRegister v 5 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

/-- The second decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets, carrying out the verifier's following logical X. -/
theorem nativeUseSecondControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 4 → NativeUseCutSpectators v split tr 6 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 1))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (0 : Fin 4) 2 (by decide)
    let c := useDecodedBit b.2.2 1
    let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 1) else 0
    let plain := logicalFrameAt 1 c false (if c then logicalCNOTAt select φ else φ)
    let ω (x : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 2).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 6 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (0 : Fin 4) 2 (by decide)
  let c := useDecodedBit b.2.2 1
  let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 1) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := logicalFrameAt 1 c false φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 1)
  let work := Function.update work₀ 1 (clearFramePad v (c,false))
  let lower := controlledFrameDecodedKeys v split tr b 1
  let ω (x : NativeUseRegister v split tr (6 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 2).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 6 b *ᵥ ψ) = gain • ω
  refine decodedSlice_of_outputFrames v split tr π 6 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseSecondControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 2).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (6 : Fin 10).succ (10-((6 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 6
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 2 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 4 => clearFramePad v (nativeUseWorkingFrame split tr b 6 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (2+2) => clearFramePad v (nativeUseLowerFrame split tr b 6 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseSecondControlled_workFrameKeys, nativeUseSecondControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 4 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 4 2 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 1) xy.2 *
        encodeRegister v 4 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    have hZero : work₀ 1 = ⟨0,0⟩ :=
      controlledFrameUpper_unused v split tr b select 1 1
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)
    rw [clearControl_nextX v 4 work₀ 1 hZero c φ₀]
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

/-- The third decoded controlled group leaves clear encoded working data
and appends its normalized clear lower track to the prior retired packets, carrying out the verifier's following logical X. -/
theorem nativeUseThirdControlled_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 3 → NativeUseCutSpectators v split tr 8 Ref → ℂ)
    (w : ControlledWord v) (b : UseDecodedRecord) (e f : Fin 8 → Pad (Positions v))
    (hW : w ∈ strictBellWords v 8 π (b.2.1 2))
    (he : ∀ j, ((MeasurementBasis.x).flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, ((MeasurementBasis.z).flipSupport (f j)).card < 3 ^ v) :
    let select := useAddressPair (1 : Fin 3) 2 (by decide)
    let c := useDecodedBit b.2.2 2
    let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
        controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
          (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
    let y := w + bellPacketFaultWord v 8 e f
    let raw := (packBellWords v 8).symm y
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 2) else 0
    let plain := logicalFrameAt 0 c false (if c then logicalCNOTAt select φ else φ)
    let ω (x : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :=
      let xy := (splitRetiredPackets v 4).symm x.2.2.1
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) plain x.1 (x.2.1,xy.1,x.2.2.2)
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 8 b *ᵥ ψ) = gain • ω := by
  dsimp only
  let select := useAddressPair (1 : Fin 3) 2 (by decide)
  let c := useDecodedBit b.2.2 2
  let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2) *
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c x.2.1.1.1 x.2.1.1.2
  let y := w + bellPacketFaultWord v 8 e f
  let raw := (packBellWords v 8).symm y
  let rd : Fin 8 → BellRecord v := fun i => ((raw i).1 ∘ π,(raw i).2 ∘ π)
  let gain := if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) c rd (b.2.1 2) else 0
  let φ₀ := if c then logicalCNOTAt select φ else φ
  let φ₁ := logicalFrameAt 0 c false φ₀
  let work₀ := controlledRegisterKeys (v := v) select split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c (b.2.1 2)
  let work := Function.update work₀ 0 (clearFramePad v (c,false))
  let lower := controlledFrameDecodedKeys v split tr b 2
  let ω (x : NativeUseRegister v split tr (8 : Fin 10).succ Ref) :=
    let xy := (splitRetiredPackets v 4).symm x.2.2.1
    encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 (x.2.1,xy.1,x.2.2.2)
  change measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 8 b *ᵥ ψ) = gain • ω
  refine decodedSlice_of_outputFrames v split tr π 8 b y ψ gain ω ?_
  intro x
  have hRaw := nativeUseThirdControlled_clearSlice v split tr π φ w b e f hW he hf x
  dsimp only at hRaw
  refine hRaw.trans ?_
  let xy := (splitRetiredPackets v 4).symm x.2.2.1
  let R := NativeUseResourceTail v split tr (8 : Fin 10).succ (10-((8 : Fin 10).succ : ℕ))
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b 8
  have hF : F = packetBankPadMatrix (Equiv.refl _) work ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (Fin.append (fun _ : Fin 4 => ⟨0,0⟩) (trackKeys tr lower true)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) := by
    unfold F nativeUseOutputFrameMatrix
    change packetBankPadMatrix (Equiv.refl _) (fun j : Fin 3 => clearFramePad v (nativeUseWorkingFrame split tr b 8 j)) ⊗ₖ
      ((1 : Matrix R R ℂ) ⊗ₖ (packetBankPadMatrix (Equiv.refl _)
        (fun j : Fin (4+2) => clearFramePad v (nativeUseLowerFrame split tr b 8 j)) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
    rw [nativeUseThirdControlled_workFrameKeys, nativeUseThirdControlled_lowerFrameKeys]
    rfl
  have hAct : (F *ᵥ ω) x = encodedCNOTLowerTrack v tr (Equiv.refl _) lower xy.2 *
      encodeRegister v 3 (Equiv.refl _) work φ₁ x.1 (x.2.1,xy.1,x.2.2.2) := by
    rw [hF]
    exact retiredControlled_applyFrames v 3 4 tr work lower φ₁ x
  change (if bellPairHistoryPasses v 8 π e f then
    controlledCNOTRawScalar split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) c rd (b.2.1 2) xy.2 *
        encodeRegister v 3 (Equiv.refl _) work₀ φ₀ x.1 (x.2.1,xy.1,x.2.2.2) else 0) =
      gain * (F *ᵥ ω) x
  rw [hAct]
  unfold gain
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h, controlledCNOTRawScalar_splitLower]
    dsimp only
    have hZero : work₀ 0 = ⟨0,0⟩ :=
      controlledFrameUpper_unused v split tr b select 2 0
        (by rintro ⟨i, hi⟩; fin_cases i <;> cases hi)
    rw [clearControl_nextX v 3 work₀ 0 hZero c φ₀]
    exact mul_assoc _ _ _
  · rw [if_neg h, if_neg h, zero_mul]

end QSampVerif.CCZInjection
