import Theorems.Lem_QSampVerif_CCZNativeGroupGain
import Theorems.Lem_QSampVerif_CCZNativeClearState

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- The type of the decoded outcome at this exact original cut. -/
def NativeUseReadLabel : NativeUseGroup → Type
  | .hadamard _ => BellLabel
  | .controlled _ => Fin 8 → BellLabel
  | .direct _ => Bool

/-- The refinement recorded at the selected cut of a complete decoder table. -/
def nativeUseLabel (b : UseDecodedRecord) : (g : NativeUseGroup) → NativeUseReadLabel g
  | .hadamard h => b.1 h
  | .controlled c => b.2.1 c
  | .direct d => useDecodedBit b.2.2 d

/-- The deterministic original strict decoder, on the unshifted hidden
word. The shifted row is used for the quantum operator independently. -/
noncomputable def nativeUseDecodeWord (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (g : NativeUseGroup) → W v g → Option (NativeUseReadLabel g)
  | .hadamard _, w => decodeBell v π ⟨0,0⟩ ⟨0,0⟩ ((packBellWords v 1).symm w 0)
  | .controlled _, w => decodeBellPairs v 8 π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ((packBellWords v 8).symm w)
  | .direct d, w => (if d = 0 then MeasurementBasis.x else MeasurementBasis.z).decode v π ⟨0,0⟩
    ((useReportWord v).symm w)

private theorem oneBell_clearLabel (v : ℕ) (π : Equiv.Perm (Positions v))
    (raw : BellRecord v) (b : BellLabel) :
    decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw = some b ↔
      (MeasurementBasis.x).decode v π ⟨0,0⟩ raw.1 = some b.1 ∧
      (MeasurementBasis.z).decode v π ⟨0,0⟩ raw.2 = some b.2 := by
  rcases b with ⟨x,z⟩
  have hz : cnotPadUpdate (⟨0,0⟩ : Pad (Positions v)) ⟨0,0⟩ =
      (⟨0,0⟩,⟨0,0⟩) := by simp [cnotPadUpdate]
  unfold decodeBell MeasurementBasis.decode
  rw [hz]
  cases decodeRawX (strictDecX (Steane.checks v)) π ⟨0,0⟩ raw.1 <;>
    cases decodeRawZ (strictDecZ (Steane.checks v)) π ⟨0,0⟩ raw.2 <;> simp

/-- The strict compatible-word fibers are the preimages of one deterministic
decoder. Distinct labels of the same read cannot charge the same word. -/
theorem nativeUseGroupAcceptSet_mem_iff_decode (v : ℕ) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord) (g : NativeUseGroup) (w : W v g) :
    w ∈ nativeUseGroupAcceptSet v π b g ↔ nativeUseDecodeWord v π g w = some (nativeUseLabel b g) := by
  cases g with
  | hadamard h =>
    let a := (packBellWords v 1).symm w
    simp only [nativeUseGroupAcceptSet, strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and,
      nativeUseDecodeWord, nativeUseLabel]
    have hBell := oneBell_clearLabel v π (a 0) (b.1 h)
    constructor
    · intro hAll
      exact hBell.2 (hAll 0)
    · intro hDec i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hBell.1 hDec
  | controlled c =>
    simp only [nativeUseGroupAcceptSet, strictBellWords, Finset.mem_filter, Finset.mem_univ, true_and,
      nativeUseDecodeWord, nativeUseLabel]
    let raw := (packBellWords v 8).symm w
    have h := decodeBellPairs_eq_some v 8 π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) raw (b.2.1 c)
    exact (forall_congr' fun i => (oneBell_clearLabel v π (raw i) (b.2.1 c i)).symm).trans h.symm
  | direct d =>
    simp only [nativeUseGroupAcceptSet, strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and,
      nativeUseDecodeWord, nativeUseLabel]

/-- The record tracks exactly the outcomes that have already been read.
Its state can be filled arbitrarily at unread positions. -/
def nativeUsePrefixAgreement (k : ℕ) (b b' : UseDecodedRecord) : Prop :=
  ∀ j : Fin 10, j.val < k → nativeUseLabel b (nativeUseLayerGroup j) = nativeUseLabel b' (nativeUseLayerGroup j)

private theorem labelsHadamard₀ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 0 < k) : b.1 0 = b'.1 0 := h 0 hk
private theorem labelsHadamard₁ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 2 < k) : b.1 1 = b'.1 1 := h 2 hk
private theorem labelsHadamard₂ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 4 < k) : b.1 2 = b'.1 2 := h 4 hk
private theorem labelsHadamard₃ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 9 < k) : b.1 3 = b'.1 3 := h 9 hk
private theorem labelsControl₀ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 3 < k) : b.2.1 0 = b'.2.1 0 := h 3 hk
private theorem labelsControl₁ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 6 < k) : b.2.1 1 = b'.2.1 1 := h 6 hk
private theorem labelsControl₂ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 8 < k) : b.2.1 2 = b'.2.1 2 := h 8 hk
private theorem labelsDirect₀ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 1 < k) : useDecodedBit b.2.2 0 = useDecodedBit b'.2.2 0 := h 1 hk
private theorem labelsDirect₁ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 5 < k) : useDecodedBit b.2.2 1 = useDecodedBit b'.2.2 1 := h 5 hk
private theorem labelsDirect₂ {k : ℕ} {b b' : UseDecodedRecord} (h : nativeUsePrefixAgreement k b b')
    (hk : 7 < k) : useDecodedBit b.2.2 2 = useDecodedBit b'.2.2 2 := h 7 hk

/-- Selection of the next native resource uses only already decoded read
outcomes. In particular, an unopened controlled pair's selection never
depends on its own future Bell reports. -/
theorem nativeUseClearResource_usesPrefix (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : UseDecodedRecord) (s : Fin 10) (h : nativeUsePrefixAgreement s b b') :
    nativeUseClearResource v split tr b (nativeUseLayerGroup s) =
      nativeUseClearResource v split tr b' (nativeUseLayerGroup s) := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · change nativeUseClearResource v split tr b (.controlled 0) =
      nativeUseClearResource v split tr b' (.controlled 0)
    exact congrArg (fun bit => fun x : (NativeUseGroup.controlled 0).resources v split tr =>
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) bit x.1 x.2) (labelsDirect₀ h (by decide))
  · rfl
  · rfl
  · change nativeUseClearResource v split tr b (.controlled 1) =
      nativeUseClearResource v split tr b' (.controlled 1)
    exact congrArg (fun bit => fun x : (NativeUseGroup.controlled 1).resources v split tr =>
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) bit x.1 x.2) (labelsDirect₁ h (by decide))
  · rfl
  · change nativeUseClearResource v split tr b (.controlled 2) =
      nativeUseClearResource v split tr b' (.controlled 2)
    exact congrArg (fun bit => fun x : (NativeUseGroup.controlled 2).resources v split tr =>
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
        (fun _ => ⟨0,0⟩) bit x.1 x.2) (labelsDirect₂ h (by decide))
  · rfl

/-- The work-wire correction is determined by the decoded prefix through
the current measurement. -/
theorem nativeUseWorkingFrame_usesPrefix
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : UseDecodedRecord) (s : Fin 10) (h : nativeUsePrefixAgreement (s.val+1) b b') :
    nativeUseWorkingFrame split tr b s = nativeUseWorkingFrame split tr b' s := by
  funext j
  fin_cases s
  · simp [nativeUseWorkingFrame, labelsHadamard₀ h (by decide)]
  · rfl
  · simp [nativeUseWorkingFrame, labelsHadamard₁ h (by decide)]
  · simp [nativeUseWorkingFrame, nativeUseControlledFrame, labelsControl₀ h (by decide), labelsDirect₀ h (by decide)]
  · simp [nativeUseWorkingFrame, labelsHadamard₂ h (by decide), labelsDirect₀ h (by decide)]
  · rfl
  · simp [nativeUseWorkingFrame, nativeUseControlledFrame, labelsControl₁ h (by decide), labelsDirect₁ h (by decide)]
  · rfl
  · simp [nativeUseWorkingFrame, nativeUseControlledFrame, labelsControl₂ h (by decide), labelsDirect₂ h (by decide)]
  · simp [nativeUseWorkingFrame, labelsHadamard₃ h (by decide)]

/-- The correction on retired lower tracks is determined by the same
decoded prefix. -/
theorem nativeUseLowerFrame_usesPrefix
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : UseDecodedRecord) (s : Fin 10) (h : nativeUsePrefixAgreement (s.val+1) b b') :
    nativeUseLowerFrame split tr b s = nativeUseLowerFrame split tr b' s := by
  funext j
  fin_cases s
  · rfl
  · rfl
  · rfl
  · simp [nativeUseLowerFrame, nativeUseControlledFrame, labelsControl₀ h (by decide), labelsDirect₀ h (by decide)]
  · rfl
  · rfl
  · simp [nativeUseLowerFrame, nativeUseControlledFrame, labelsControl₁ h (by decide), labelsDirect₁ h (by decide)]
  · rfl
  · simp [nativeUseLowerFrame, nativeUseControlledFrame, labelsControl₂ h (by decide), labelsDirect₂ h (by decide)]
  · rfl

/-- Output correction at the native cut uses only the current decoded word
and earlier measured outcomes. No future refinement changes its action. -/
theorem nativeUseOutputFrame_usesPrefix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : UseDecodedRecord) (s : Fin 10) (h : nativeUsePrefixAgreement (s.val+1) b b') :
    nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s =
      nativeUseOutputFrameMatrix (Ref := Ref) v split tr b' s := by
  unfold nativeUseOutputFrameMatrix
  rw [nativeUseWorkingFrame_usesPrefix split tr b b' s h,nativeUseLowerFrame_usesPrefix split tr b b' s h]

end QSampVerif.CCZInjection
