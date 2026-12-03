import Theorems.Lem_QSampVerif_CCZNativeClearState
import Theorems.Lem_QSampVerif_CCZNativeGroupGain
import Theorems.Lem_QSampVerif_CCZNativeGroupedLogical
import Theorems.Lem_QSampVerif_CCZNativePlacedFirstHadamard
import Theorems.Lem_QSampVerif_CCZNativePlacedLaterHadamards
import Theorems.Lem_QSampVerif_CCZNativePlacedFinalDirects
import Theorems.Lem_QSampVerif_CCZNativePlacedDecodedControlled

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private theorem lowerCount_eq_pairs (s : Fin 11) : (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

/-- The tensor encoder keeps every independent scalar on the spectator
fiber, including the unopened resource factors in a native cut. -/
theorem encodeRegister_mulRef {A B : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (φ : Qubits n → B → ℂ) (project : A → B) (g : A → ℂ)
    (a : RegisterBasis v n) (r : A) :
    encodeRegister v n π k (fun b r => g r * φ b (project r)) a r =
      g r * encodeRegister v n π k φ a (project r) := by
  simp only [encodeRegister, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The cut spectator fiber contributes the remaining clear resources and
the already retired normalized lower tracks. -/
noncomputable def nativeUseCutSpectatorCoeff {Ref : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 10)
    (x : NativeUseCutSpectators v split tr s Ref) : ℂ :=
  nativeUseClearResourceTail v split tr b (s+1) (9-s) x.1 *
    nativeUseClearLower v tr (nativeUseLowerCount s.castSucc / 2)
      (x.2.1 ∘ (finCongr (lowerCount_eq_pairs s.castSucc)))

/-- Appending to the clear lower bank introduces exactly the amplitude of
the newly retired independent pair at its addressed basis word. -/
theorem nativeUseClearLower_extract_append (v m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : RegisterBasis v ((m+1)*2)) :
    nativeUseClearLower v tr (m+1) x =
      nativeUseClearLower v tr m ((appendClearLower v m).symm x).1 *
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) ((appendClearLower v m).symm x).2 := rfl

private abbrev Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- The initial pair of addressed CNOTs and H cut act on the canonical
clear resource tensor with the exact recovered native-history gain. -/
theorem nativeUseClearFirstStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 6 → Ref → ℂ)
    (q : Word v (.hadamard 0) × Word v (.hadamard 0)) (w : Word v (.hadamard 0))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.hadamard 0))
    (hLow : nativeUseGroupLowWeight v (.hadamard 0) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 0 b *ᵥ
      nativeUseClearBoundary v split tr b 0 φ) =
        nativeUseGroupGain v split tr π b (.hadamard 0) q w •
          nativeUseClearBoundary v split tr b 1 (nativeUseGroupedLogicalStep b 0 φ) := by
  let R := NativeUseCutSpectators v split tr 0 Ref
  let e := nativeUseFaultPacket v (.hadamard 0) q false
  let f := nativeUseFaultPacket v (.hadamard 0) q true
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 0 r
  let τ (a : Qubits 6) (r : R) := g r * φ a r.2.2
  let res (x : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  let ψ (x : NativeUseRegister v split tr (0 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
  have hIn : nativeUseClearBoundary v split tr b 0 φ = ψ := by
    funext x
    change (res x.2.1.1 * nativeUseClearResourceTail v split tr b 1 9 x.2.1.2) *
      nativeUseClearLower v tr 0 x.2.2.1 *
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
    have h := encodeRegister_mulRef v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    change _ = (nativeUseClearResourceTail v split tr b 1 9 x.2.1.2 * nativeUseClearLower v tr 0 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (0 : Fin 10).succ Ref =>
        encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 0 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b 1 (nativeUseGroupedLogicalStep b 0 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 0 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 0 τ = _ at h
    rw [h]
    exact (encodeRegister_mulRef v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 0 φ) (fun r : R => r.2.2) g x.1 x.2).trans rfl
  let flip : Word v (.hadamard 0) := bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hFlip : flip = q.1 := nativeUseHadamardFaultWord_eq v 0 q
  have hGain : nativeUseGroupGain v split tr π b (.hadamard 0) q w =
      if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
        let y := w + flip
        let raw := (packBellWords v 1).symm y 0
        authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 0)
      else 0 := by
    simp only [nativeUseGroupGain, nativeHadamard_groupPasses]
    rw [hFlip]
  rw [hIn, ← hFlip, hGain]
  exact (nativeUseFirstHadamard_decodedSlice v split tr π τ w b e f hW (hLow false) (hLow true)).trans
    (congrArg (fun x => _ • x) hOut)

private theorem nativeUseClearFirstDirectStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 6 → Ref → ℂ)
    (q : Word v (.direct 0) × Word v (.direct 0)) (w : Word v (.direct 0))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.direct 0))
    (hLow : nativeUseGroupLowWeight v (.direct 0) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 1 b *ᵥ
      nativeUseClearBoundary v split tr b (1 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.direct 0) q w •
          nativeUseClearBoundary v split tr b (1 : Fin 10).succ (nativeUseGroupedLogicalStep b 1 φ) := by
  let R := NativeUseCutSpectators v split tr 1 Ref
  let e := nativeUseFaultPacket v (.direct 0) q ()
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 1 r
  let τ (a : Qubits 6) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
  have hIn : nativeUseClearBoundary v split tr b (1 : Fin 10).castSucc φ = ψ := by
    funext x
    change ((1 : ℂ) * nativeUseClearResourceTail v split tr b 2 8 x.2.1.2) *
      nativeUseClearLower v tr 0 x.2.2.1 *
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
    have h := encodeRegister_mulRef v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 2 8 x.2.1.2 * nativeUseClearLower v tr 0 x.2.2.1) * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (1 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 1 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (1 : Fin 10).succ (nativeUseGroupedLogicalStep b 1 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 1 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 1 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 1 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseFirstDirect_decodedSlice v split tr π τ w b e hW (hLow ())
  rw [hIn]
  let flip : Word v (.direct 0) := (directWordPad v .x e).1
  have hFlip : flip = q.1 := nativeUseDirectFaultWord_eq v 0 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeDirect_groupPasses]
  let G (z : Word v (.direct 0)) :=
    if (MeasurementBasis.x).undetectedFlip v π e then
      directUnpaddedScale .x v ((useReportWord v).symm (w+z))
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearSecondHadamardStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 5 → Ref → ℂ)
    (q : Word v (.hadamard 1) × Word v (.hadamard 1)) (w : Word v (.hadamard 1))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.hadamard 1))
    (hLow : nativeUseGroupLowWeight v (.hadamard 1) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 2 b *ᵥ
      nativeUseClearBoundary v split tr b (2 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.hadamard 1) q w •
          nativeUseClearBoundary v split tr b (2 : Fin 10).succ (nativeUseGroupedLogicalStep b 2 φ) := by
  let R := NativeUseCutSpectators v split tr 2 Ref
  let e := nativeUseFaultPacket v (.hadamard 1) q false
  let f := nativeUseFaultPacket v (.hadamard 1) q true
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 2 r
  let τ (a : Qubits 5) (r : R) := g r * φ a r.2.2
  let res (x : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  let ψ (x : NativeUseRegister v split tr (2 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
  have hIn : nativeUseClearBoundary v split tr b (2 : Fin 10).castSucc φ = ψ := by
    funext x
    change (res x.2.1.1 * nativeUseClearResourceTail v split tr b 3 7 x.2.1.2) *
      nativeUseClearLower v tr 0 x.2.2.1 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
    have h := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 3 7 x.2.1.2 * nativeUseClearLower v tr 0 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (2 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 2 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (2 : Fin 10).succ (nativeUseGroupedLogicalStep b 2 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 2 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 2 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 2 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseSecondHadamard_decodedSlice v split tr π τ w b e f hW (hLow false) (hLow true)
  rw [hIn]
  let flip : Word v (.hadamard 1) := bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hFlip : flip = q.1 := nativeUseHadamardFaultWord_eq v 1 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeHadamard_groupPasses]
  let G (z : Word v (.hadamard 1)) :=
    let raw := (packBellWords v 1).symm (w+z) 0
    if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 1)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearFirstControlledStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 5 → Ref → ℂ)
    (q : Word v (.controlled 0) × Word v (.controlled 0)) (w : Word v (.controlled 0))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.controlled 0))
    (hLow : nativeUseGroupLowWeight v (.controlled 0) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 3 b *ᵥ
      nativeUseClearBoundary v split tr b (3 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.controlled 0) q w •
          nativeUseClearBoundary v split tr b (3 : Fin 10).succ (nativeUseGroupedLogicalStep b 3 φ) := by
  let R := NativeUseCutSpectators v split tr 3 Ref
  let e j := nativeUseFaultPacket v (.controlled 0) q (j,false)
  let f j := nativeUseFaultPacket v (.controlled 0) q (j,true)
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 3 r
  let τ (a : Qubits 5) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (3 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 0) x.2.1.1.1 x.2.1.1.2
  have hIn : nativeUseClearBoundary v split tr b (3 : Fin 10).castSucc φ = ψ := by
    funext x
    change (controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 0) x.2.1.1.1 x.2.1.1.2 * nativeUseClearResourceTail v split tr b 4 6 x.2.1.2) *
      nativeUseClearLower v tr 0 x.2.2.1 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 0) x.2.1.1.1 x.2.1.1.2
    have h := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 4 6 x.2.1.2 * nativeUseClearLower v tr 0 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (3 : Fin 10).succ Ref =>
        let xy := (splitRetiredPackets v 0).symm x.2.2.1
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
          encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (nativeUseGroupedLogicalStep b 3 τ) x.1 (x.2.1,xy.1,x.2.2.2)) =
      nativeUseClearBoundary v split tr b (3 : Fin 10).succ (nativeUseGroupedLogicalStep b 3 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 3 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 3 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 3 φ) (fun r : R => r.2.2) g x.1 ((x.2.1,((splitRetiredPackets v 0).symm x.2.2.1).1,x.2.2.2))
    let xy := (splitRetiredPackets v 0).symm x.2.2.1
    refine (congrArg (encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 * ·) hE).trans ?_
    have hLower : nativeUseClearLower v tr 1 x.2.2.1 =
        nativeUseClearLower v tr 0 xy.1 * encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 :=
      nativeUseClearLower_extract_append v 0 tr x.2.2.1
    change encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        ((nativeUseClearResourceTail v split tr b 4 6 x.2.1 * nativeUseClearLower v tr 0 xy.1) *
          encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 3 φ) x.1 x.2.2.2) =
      nativeUseClearResourceTail v split tr b 4 6 x.2.1 * nativeUseClearLower v tr 1 x.2.2.1 *
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 3 φ) x.1 x.2.2.2
    rw [hLower]
    ring
  have hSlice := nativeUseFirstControlled_decodedSlice v split tr π τ w b e f hW (fun j => hLow (j,false)) (fun j => hLow (j,true))
  rw [hIn]
  let flip : Word v (.controlled 0) := bellPacketFaultWord v 8 e f
  have hFlip : flip = q.1 := nativeUseControlledFaultWord_eq v 0 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeControlled_groupPasses]
  let G (z : Word v (.controlled 0)) :=
    let raw := (packBellWords v 8).symm (w+z)
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 0) rd (b.2.1 0)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearThirdHadamardStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 5 → Ref → ℂ)
    (q : Word v (.hadamard 2) × Word v (.hadamard 2)) (w : Word v (.hadamard 2))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.hadamard 2))
    (hLow : nativeUseGroupLowWeight v (.hadamard 2) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 4 b *ᵥ
      nativeUseClearBoundary v split tr b (4 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.hadamard 2) q w •
          nativeUseClearBoundary v split tr b (4 : Fin 10).succ (nativeUseGroupedLogicalStep b 4 φ) := by
  let R := NativeUseCutSpectators v split tr 4 Ref
  let e := nativeUseFaultPacket v (.hadamard 2) q false
  let f := nativeUseFaultPacket v (.hadamard 2) q true
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 4 r
  let τ (a : Qubits 5) (r : R) := g r * φ a r.2.2
  let res (x : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  let ψ (x : NativeUseRegister v split tr (4 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
  have hIn : nativeUseClearBoundary v split tr b (4 : Fin 10).castSucc φ = ψ := by
    funext x
    change (res x.2.1.1 * nativeUseClearResourceTail v split tr b 5 5 x.2.1.2) *
      nativeUseClearLower v tr 1 x.2.2.1 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
    have h := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 5 5 x.2.1.2 * nativeUseClearLower v tr 1 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (4 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 4 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (4 : Fin 10).succ (nativeUseGroupedLogicalStep b 4 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 4 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 4 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 4 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseThirdHadamard_decodedSlice v split tr π τ w b e f hW (hLow false) (hLow true)
  rw [hIn]
  let flip : Word v (.hadamard 2) := bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hFlip : flip = q.1 := nativeUseHadamardFaultWord_eq v 2 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeHadamard_groupPasses]
  let G (z : Word v (.hadamard 2)) :=
    let raw := (packBellWords v 1).symm (w+z) 0
    if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 2)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearSecondDirectStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 5 → Ref → ℂ)
    (q : Word v (.direct 1) × Word v (.direct 1)) (w : Word v (.direct 1))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.direct 1))
    (hLow : nativeUseGroupLowWeight v (.direct 1) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 5 b *ᵥ
      nativeUseClearBoundary v split tr b (5 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.direct 1) q w •
          nativeUseClearBoundary v split tr b (5 : Fin 10).succ (nativeUseGroupedLogicalStep b 5 φ) := by
  let R := NativeUseCutSpectators v split tr 5 Ref
  let e := nativeUseFaultPacket v (.direct 1) q ()
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 5 r
  let τ (a : Qubits 5) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (5 : Fin 10).castSucc Ref) :=
    encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
  have hIn : nativeUseClearBoundary v split tr b (5 : Fin 10).castSucc φ = ψ := by
    funext x
    change ((1 : ℂ) * nativeUseClearResourceTail v split tr b 6 4 x.2.1.2) *
      nativeUseClearLower v tr 1 x.2.2.1 *
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
    have h := encodeRegister_mulRef v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 6 4 x.2.1.2 * nativeUseClearLower v tr 1 x.2.2.1) * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (5 : Fin 10).succ Ref =>
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 5 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (5 : Fin 10).succ (nativeUseGroupedLogicalStep b 5 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 5 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 5 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 5 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseSecondDirect_decodedSlice v split tr π τ w b e hW (hLow ())
  rw [hIn]
  let flip : Word v (.direct 1) := (directWordPad v .z e).1
  have hFlip : flip = q.1 := nativeUseDirectFaultWord_eq v 1 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeDirect_groupPasses]
  let G (z : Word v (.direct 1)) :=
    if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm (w+z))
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearSecondControlledStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 4 → Ref → ℂ)
    (q : Word v (.controlled 1) × Word v (.controlled 1)) (w : Word v (.controlled 1))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.controlled 1))
    (hLow : nativeUseGroupLowWeight v (.controlled 1) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 6 b *ᵥ
      nativeUseClearBoundary v split tr b (6 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.controlled 1) q w •
          nativeUseClearBoundary v split tr b (6 : Fin 10).succ (nativeUseGroupedLogicalStep b 6 φ) := by
  let R := NativeUseCutSpectators v split tr 6 Ref
  let e j := nativeUseFaultPacket v (.controlled 1) q (j,false)
  let f j := nativeUseFaultPacket v (.controlled 1) q (j,true)
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 6 r
  let τ (a : Qubits 4) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (6 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 1) x.2.1.1.1 x.2.1.1.2
  have hIn : nativeUseClearBoundary v split tr b (6 : Fin 10).castSucc φ = ψ := by
    funext x
    change (controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 1) x.2.1.1.1 x.2.1.1.2 * nativeUseClearResourceTail v split tr b 7 3 x.2.1.2) *
      nativeUseClearLower v tr 1 x.2.2.1 *
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 1) x.2.1.1.1 x.2.1.1.2
    have h := encodeRegister_mulRef v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 7 3 x.2.1.2 * nativeUseClearLower v tr 1 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (6 : Fin 10).succ Ref =>
        let xy := (splitRetiredPackets v 2).symm x.2.2.1
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
          encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (nativeUseGroupedLogicalStep b 6 τ) x.1 (x.2.1,xy.1,x.2.2.2)) =
      nativeUseClearBoundary v split tr b (6 : Fin 10).succ (nativeUseGroupedLogicalStep b 6 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 6 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 6 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 6 φ) (fun r : R => r.2.2) g x.1 ((x.2.1,((splitRetiredPackets v 2).symm x.2.2.1).1,x.2.2.2))
    let xy := (splitRetiredPackets v 2).symm x.2.2.1
    refine (congrArg (encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 * ·) hE).trans ?_
    have hLower : nativeUseClearLower v tr 2 x.2.2.1 =
        nativeUseClearLower v tr 1 xy.1 * encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 :=
      nativeUseClearLower_extract_append v 1 tr x.2.2.1
    change encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        ((nativeUseClearResourceTail v split tr b 7 3 x.2.1 * nativeUseClearLower v tr 1 xy.1) *
          encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 6 φ) x.1 x.2.2.2) =
      nativeUseClearResourceTail v split tr b 7 3 x.2.1 * nativeUseClearLower v tr 2 x.2.2.1 *
        encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 6 φ) x.1 x.2.2.2
    rw [hLower]
    ring
  have hSlice := nativeUseSecondControlled_decodedSlice v split tr π τ w b e f hW (fun j => hLow (j,false)) (fun j => hLow (j,true))
  rw [hIn]
  let flip : Word v (.controlled 1) := bellPacketFaultWord v 8 e f
  have hFlip : flip = q.1 := nativeUseControlledFaultWord_eq v 1 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeControlled_groupPasses]
  let G (z : Word v (.controlled 1)) :=
    let raw := (packBellWords v 8).symm (w+z)
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 1) rd (b.2.1 1)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearThirdDirectStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 4 → Ref → ℂ)
    (q : Word v (.direct 2) × Word v (.direct 2)) (w : Word v (.direct 2))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.direct 2))
    (hLow : nativeUseGroupLowWeight v (.direct 2) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 7 b *ᵥ
      nativeUseClearBoundary v split tr b (7 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.direct 2) q w •
          nativeUseClearBoundary v split tr b (7 : Fin 10).succ (nativeUseGroupedLogicalStep b 7 φ) := by
  let R := NativeUseCutSpectators v split tr 7 Ref
  let e := nativeUseFaultPacket v (.direct 2) q ()
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 7 r
  let τ (a : Qubits 4) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (7 : Fin 10).castSucc Ref) :=
    encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
  have hIn : nativeUseClearBoundary v split tr b (7 : Fin 10).castSucc φ = ψ := by
    funext x
    change ((1 : ℂ) * nativeUseClearResourceTail v split tr b 8 2 x.2.1.2) *
      nativeUseClearLower v tr 2 x.2.2.1 *
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2)
    have h := encodeRegister_mulRef v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 4 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 8 2 x.2.1.2 * nativeUseClearLower v tr 2 x.2.2.1) * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (7 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 7 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (7 : Fin 10).succ (nativeUseGroupedLogicalStep b 7 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 7 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 7 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 7 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseThirdDirect_decodedSlice v split tr π τ w b e hW (hLow ())
  rw [hIn]
  let flip : Word v (.direct 2) := (directWordPad v .z e).1
  have hFlip : flip = q.1 := nativeUseDirectFaultWord_eq v 2 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeDirect_groupPasses]
  let G (z : Word v (.direct 2)) :=
    if (MeasurementBasis.z).undetectedFlip v π e then
      directUnpaddedScale .z v ((useReportWord v).symm (w+z))
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearThirdControlledStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 3 → Ref → ℂ)
    (q : Word v (.controlled 2) × Word v (.controlled 2)) (w : Word v (.controlled 2))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.controlled 2))
    (hLow : nativeUseGroupLowWeight v (.controlled 2) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 8 b *ᵥ
      nativeUseClearBoundary v split tr b (8 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.controlled 2) q w •
          nativeUseClearBoundary v split tr b (8 : Fin 10).succ (nativeUseGroupedLogicalStep b 8 φ) := by
  let R := NativeUseCutSpectators v split tr 8 Ref
  let e j := nativeUseFaultPacket v (.controlled 2) q (j,false)
  let f j := nativeUseFaultPacket v (.controlled 2) q (j,true)
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 8 r
  let τ (a : Qubits 3) (r : R) := g r * φ a r.2.2
  let ψ (x : NativeUseRegister v split tr (8 : Fin 10).castSucc Ref) :=
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 2) x.2.1.1.1 x.2.1.1.2
  have hIn : nativeUseClearBoundary v split tr b (8 : Fin 10).castSucc φ = ψ := by
    funext x
    change (controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 2) x.2.1.1.1 x.2.1.1.2 * nativeUseClearResourceTail v split tr b 9 1 x.2.1.2) *
      nativeUseClearLower v tr 2 x.2.2.1 *
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 2) x.2.1.1.1 x.2.1.1.2
    have h := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 9 1 x.2.1.2 * nativeUseClearLower v tr 2 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (8 : Fin 10).succ Ref =>
        let xy := (splitRetiredPackets v 4).symm x.2.2.1
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
          encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (nativeUseGroupedLogicalStep b 8 τ) x.1 (x.2.1,xy.1,x.2.2.2)) =
      nativeUseClearBoundary v split tr b (8 : Fin 10).succ (nativeUseGroupedLogicalStep b 8 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 8 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 8 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 8 φ) (fun r : R => r.2.2) g x.1 ((x.2.1,((splitRetiredPackets v 4).symm x.2.2.1).1,x.2.2.2))
    let xy := (splitRetiredPackets v 4).symm x.2.2.1
    refine (congrArg (encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 * ·) hE).trans ?_
    have hLower : nativeUseClearLower v tr 3 x.2.2.1 =
        nativeUseClearLower v tr 2 xy.1 * encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 :=
      nativeUseClearLower_extract_append v 2 tr x.2.2.1
    change encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) xy.2 *
        ((nativeUseClearResourceTail v split tr b 9 1 x.2.1 * nativeUseClearLower v tr 2 xy.1) *
          encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 8 φ) x.1 x.2.2.2) =
      nativeUseClearResourceTail v split tr b 9 1 x.2.1 * nativeUseClearLower v tr 3 x.2.2.1 *
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseGroupedLogicalStep b 8 φ) x.1 x.2.2.2
    rw [hLower]
    ring
  have hSlice := nativeUseThirdControlled_decodedSlice v split tr π τ w b e f hW (fun j => hLow (j,false)) (fun j => hLow (j,true))
  rw [hIn]
  let flip : Word v (.controlled 2) := bellPacketFaultWord v 8 e f
  have hFlip : flip = q.1 := nativeUseControlledFaultWord_eq v 2 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeControlled_groupPasses]
  let G (z : Word v (.controlled 2)) :=
    let raw := (packBellWords v 8).symm (w+z)
    let rd : Fin 8 → BellRecord v := fun j => ((raw j).1 ∘ π,(raw j).2 ∘ π)
    if bellPairHistoryPasses v 8 π e f then
      controlledBellRawGain split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (useDecodedBit b.2.2 2) rd (b.2.1 2)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip


private theorem nativeUseClearFourthHadamardStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (φ : Qubits 3 → Ref → ℂ)
    (q : Word v (.hadamard 3) × Word v (.hadamard 3)) (w : Word v (.hadamard 3))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (.hadamard 3))
    (hLow : nativeUseGroupLowWeight v (.hadamard 3) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 9 b *ᵥ
      nativeUseClearBoundary v split tr b (9 : Fin 10).castSucc φ) =
        nativeUseGroupGain v split tr π b (.hadamard 3) q w •
          nativeUseClearBoundary v split tr b (9 : Fin 10).succ (nativeUseGroupedLogicalStep b 9 φ) := by
  let R := NativeUseCutSpectators v split tr 9 Ref
  let e := nativeUseFaultPacket v (.hadamard 3) q false
  let f := nativeUseFaultPacket v (.hadamard 3) q true
  let g (r : R) := nativeUseCutSpectatorCoeff v split tr b 9 r
  let τ (a : Qubits 3) (r : R) := g r * φ a r.2.2
  let res (x : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  let ψ (x : NativeUseRegister v split tr (9 : Fin 10).castSucc Ref) :=
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
  have hIn : nativeUseClearBoundary v split tr b (9 : Fin 10).castSucc φ = ψ := by
    funext x
    change (res x.2.1.1 * nativeUseClearResourceTail v split tr b 10 0 x.2.1.2) *
      nativeUseClearLower v tr 3 x.2.2.1 *
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2 =
      encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) * res x.2.1.1
    have h := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ
      (fun r : R => r.2.2) g x.1 (x.2.1.2,x.2.2)
    change encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) τ x.1 (x.2.1.2,x.2.2) = _ at h
    rw [h]
    unfold g nativeUseCutSpectatorCoeff
    change _ = (nativeUseClearResourceTail v split tr b 10 0 x.2.1.2 * nativeUseClearLower v tr 3 x.2.2.1) * _ * _
    ring
  have hOut :
      (fun x : NativeUseRegister v split tr (9 : Fin 10).succ Ref =>
        encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (nativeUseGroupedLogicalStep b 9 τ) x.1 x.2) =
      nativeUseClearBoundary v split tr b (9 : Fin 10).succ (nativeUseGroupedLogicalStep b 9 φ) := by
    funext x
    have h := nativeUseGroupedLogicalStep_mulRef b 9 φ (fun r : R => r.2.2) g
    change nativeUseGroupedLogicalStep b 9 τ = _ at h
    rw [h]
    have hE := encodeRegister_mulRef v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (nativeUseGroupedLogicalStep b 9 φ) (fun r : R => r.2.2) g x.1 (x.2)
    exact hE.trans rfl
  have hSlice := nativeUseFourthHadamard_decodedSlice v split tr π τ w b e f hW (hLow false) (hLow true)
  rw [hIn]
  let flip : Word v (.hadamard 3) := bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  have hFlip : flip = q.1 := nativeUseHadamardFaultWord_eq v 3 q
  rw [← hFlip]
  refine hSlice.trans ?_
  rw [← hOut]
  congr 1
  simp only [nativeUseGroupGain, nativeHadamard_groupPasses]
  let G (z : Word v (.hadamard 3)) :=
    let raw := (packBellWords v 1).symm (w+z) 0
    if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
      authenticatedHadamardCoeff v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) (b.1 3)
    else 0
  change G flip = G q.1
  exact congrArg G hFlip

/-- Every actual chronological group preserves the canonical clear
state invariant, including the untouched resource factors. The scalar is
determined completely by its native Fourier label and compatible word. -/
theorem nativeUseClearStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (φ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : Word v (nativeUseLayerGroup s) × Word v (nativeUseLayerGroup s)) (w : Word v (nativeUseLayerGroup s))
    (hW : w ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup s) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ
      nativeUseClearBoundary v split tr b s.castSucc φ) =
        nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) q w •
          nativeUseClearBoundary v split tr b s.succ (nativeUseGroupedLogicalStep b s φ) := by
  fin_cases s
  · exact nativeUseClearFirstStep v split tr π b φ q w hW hLow
  · exact nativeUseClearFirstDirectStep v split tr π b φ q w hW hLow
  · exact nativeUseClearSecondHadamardStep v split tr π b φ q w hW hLow
  · exact nativeUseClearFirstControlledStep v split tr π b φ q w hW hLow
  · exact nativeUseClearThirdHadamardStep v split tr π b φ q w hW hLow
  · exact nativeUseClearSecondDirectStep v split tr π b φ q w hW hLow
  · exact nativeUseClearSecondControlledStep v split tr π b φ q w hW hLow
  · exact nativeUseClearThirdDirectStep v split tr π b φ q w hW hLow
  · exact nativeUseClearThirdControlledStep v split tr π b φ q w hW hLow
  · exact nativeUseClearFourthHadamardStep v split tr π b φ q w hW hLow

end QSampVerif.CCZInjection
