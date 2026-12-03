import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeLowWeightDirectSlice

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 650000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev S (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ref : Type*) := NativeUseCutSpectators v split tr 1 Ref

private abbrev DirectWord (v : ℕ) := Fin (3 * 7^v) → ZMod 2

private theorem zeroFramePacketBank {I : Type*} [Fintype I] [DecidableEq I] (v : ℕ) :
    packetBankPadMatrix (v := v) (Equiv.refl _) (fun _ : I => ⟨dataMask false,dataMask false⟩) = 1 := by
  have hz : dataMask (ι := Fin (7^v)) false = 0 := by funext i; simp [dataMask]
  ext a b
  simp only [hz, packetBankPadMatrix, Matrix.of_apply, Matrix.one_apply, rawZIndex, add_zero,
    Equiv.coe_refl, Function.comp_id, zero_dotProduct, PauliBinary.sign_zero, Finset.prod_const_one]
  by_cases h : a = b
  · simp only [h, if_true]
  · simp only [h, Ne.symm h, if_false]

/-- None of the three direct readouts updates the working or retired
packet frames. Their physical survivor correction is the identity. -/
theorem nativeUseDirectCut_frame {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (hs : s = 1 ∨ s = 5 ∨ s = 7) (b : UseDecodedRecord) :
    nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s = 1 := by
  have hWork : nativeUseWorkingFrame split tr b s = fun _ => (false,false) := by
    rcases hs with h | h | h <;> subst s <;> rfl
  have hLower : nativeUseLowerFrame split tr b s = fun _ => (false,false) := by
    rcases hs with h | h | h <;> subst s <;> rfl
  unfold nativeUseOutputFrameMatrix
  rw [hWork, hLower]
  change packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseWorkingCount s.succ) =>
      ⟨dataMask false,dataMask false⟩) ⊗ₖ
    ((1 : Matrix (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ)))
        (NativeUseResourceTail v split tr s.succ (10 - (s.succ : ℕ))) ℂ) ⊗ₖ
      (packetBankPadMatrix (Equiv.refl _) (fun _ : Fin (nativeUseLowerCount s.succ) =>
        ⟨dataMask false,dataMask false⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ))) = _
  rw [zeroFramePacketBank, zeroFramePacketBank, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

/-- For a direct X/Z/Z gate, the exact decoded preparation is its clear
prepared read, with only the measured-word row being removed. -/
theorem nativeUseDirectCut_prepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) (hs : s = 1 ∨ s = 5 ∨ s = 7) (b : UseDecodedRecord) :
    nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b =
      nativeUsePlacedClearPrepare v split tr π s := by
  unfold nativeUsePlacedDecodedPrepare
  rw [nativeUseDirectCut_frame v split tr s hs b, Matrix.conjTranspose_one,
    Matrix.one_kronecker_one]
  exact Matrix.one_mul _

set_option backward.isDefEq.respectTransparency false in
/-- The actual first direct X cut performs the encoded trailing-wire
projection after its prescribed CNOT, in the native addresses and with all
future resource coordinates and the quantum reference retained. -/
theorem nativeUseFirstDirect_clearSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → S v split tr Ref → ℂ)
    (w : DirectWord v) (b : Bool) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .x v π b)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (a : RegisterBasis v 5) (r : S v split tr Ref) :
    let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .x e).1
    (nativeUsePlacedClearPrepare v split tr π 1 *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e then
        directUnpaddedScale .x v ((useReportWord v).symm y) *
          encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
            (logicalReadLast .x b (nativeUseClearLogicalPrelude 1 φ)) a r
      else 0 := by
  dsimp only
  let R := S v split tr Ref
  let A := NativeUseResourceTail v split tr (1 : Fin 10) (10-(1 : Fin 10).val) ×
    (RegisterBasis v (nativeUseLowerCount (1 : Fin 10).castSucc) × Ref)
  let proj (x : A) : R := (x.1.2,x.2)
  let φ₀ (d : Qubits 6) (t : A) := φ d (proj t)
  let φ₁ : Qubits 6 → R → ℂ := nativeUseClearLogicalPrelude 1 φ
  let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (proj x.2)
  let E := nativeUseCutLoadEquiv v split tr 1 Ref
  let W₀ := nativeUseCutPreludeMatrix (Ref := Ref) v split tr 1
  have hSrc : ψ = (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) := rfl
  have hPrep : (W₀ *ᵥ ψ) ∘ E.symm = fun x : RegisterBasis v 6 × R =>
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 x.2 := by
    rw [hSrc]
    have hRun := nativeUseCutPreludeMatrix_encoded v split tr 1 φ₀
    change W₀ *ᵥ (fun x => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₀ x.1 x.2) = _ at hRun
    rw [hRun]
    rfl
  change (nativeUsePlacedClearPrepare v split tr π 1 *ᵥ ψ) (_,_) = _
  rw [nativeUsePlacedClearPrepare_route_mulVec, hPrep]
  let P := lastPacketPreparation v 5 R
  let χ (x : RegisterBasis v 6 × R) :=
    encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ₁ x.1 x.2
  let y := w + (directWordPad v .x e).1
  have hRead := congrArg (fun M => (M *ᵥ χ) (y,(a,r))) (preparePhysicalDirectRead_clear_rows v .x π P)
  exact hRead.symm.trans (nativeLastRead_loadedSlice_lowWeight v 5 .x π φ₁ w b e hW he a r)

/-- Applying the measured-word slice is evaluation at the chosen raw row. -/
theorem nativeMeasuredWordSlice_mulVec {m : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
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
/-- The actual decoded native replay at its first direct gate has exactly
the selected logical X projection after the CNOT, with a scalar determined
by the shifted report and its trap outcome. -/
theorem nativeUseFirstDirect_decodedSlice {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (φ : Qubits 6 → S v split tr Ref → ℂ)
    (w : DirectWord v) (b : UseDecodedRecord) (e : Pad (Positions v))
    (hW : w ∈ strictUseMeasurementWords .x v π b.2.2.1)
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v) :
    let ψ (x : NativeUseRegister v split tr (1 : Fin 10).castSucc Ref) :=
      encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 (x.2.1.2,x.2.2)
    let y := w + (directWordPad v .x e).1
    let gain := if (MeasurementBasis.x).undetectedFlip v π e then
      directUnpaddedScale .x v ((useReportWord v).symm y) else 0
    measuredWordSlice y *ᵥ (nativeUsePlacedDecodedPrepare v split tr π 1 b *ᵥ ψ) =
      gain • (fun x : NativeUseRegister v split tr (1 : Fin 10).succ Ref =>
        encodeRegister v 5 (Equiv.refl _) (fun _ => ⟨0,0⟩)
          (logicalReadLast .x b.2.2.1 (nativeUseClearLogicalPrelude 1 φ)) x.1 x.2) := by
  dsimp only
  rw [nativeUseDirectCut_prepare v split tr π 1 (Or.inl rfl) b]
  funext x
  rw [nativeMeasuredWordSlice_mulVec, Pi.smul_apply, smul_eq_mul]
  have h := nativeUseFirstDirect_clearSlice v split tr π φ w b.2.2.1 e hW he x.1 x.2
  exact h.trans (by split <;> simp)

end QSampVerif.CCZInjection
