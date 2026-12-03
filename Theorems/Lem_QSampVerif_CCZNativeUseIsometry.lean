import Theorems.Lem_QSampVerif_CCZNativeUseLayerLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode QAlgorithms Distillation
open scoped Matrix Classical

/-- A physical change of basis labels preserves both unitary identities. -/
theorem nativeUseUnitary_submatrix {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (W : Matrix B A ℂ) (row : C ≃ B) (col : D ≃ A)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    (W.submatrix row col)ᴴ * W.submatrix row col = 1 ∧
      W.submatrix row col * (W.submatrix row col)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv Wᴴ W col row col,
      hW.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv W Wᴴ row col row,
      hW.2, Matrix.submatrix_one_equiv]

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

private abbrev GWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact loaded native physical read is unitary on the whole live
ciphertext and arbitrary reference before the measured word is observed. -/
theorem nativeUseLoadedPrepare_unitary {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (GWord v g × Out) (GWord v g × g.survivingBasis v Ref) ℂ) :
    let W := (loadedNativeUseRound (Ref := Ref) v split tr π g raw b M).prepare
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  cases g with
  | hadamard h =>
    let n : ℕ := ![6,5,5,3] h
    let j : Fin n := ⟨![5,1,1,2] h, by fin_cases h <;> decide⟩
    let P := loadedHadamardPreparation v n j Ref
    let U := preparePhysicalBellRead v 1 (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hLoad := loadedHadamardPreparation_unitary v n j (Ref := Ref)
    have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
      constructor
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.1
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.2
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    have hU := preparePhysicalBellRead_unitary v 1 (Equiv.refl _) P hP
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
  | controlled c =>
    let n : ℕ := ![5,4,3] c
    let j : Fin n := ⟨![0,0,1] c, by fin_cases c <;> decide⟩
    let k : Fin n := ⟨![1,2,2] c, by fin_cases c <;> decide⟩
    have hjk : j ≠ k := by
      intro he
      have hval : (![0,0,1] c : ℕ) = ![1,2,2] c := congrArg (fun a : Fin n => a.val) he
      exact (by decide : ∀ a : Fin 3, (![0,0,1] a : ℕ) ≠ ![1,2,2] a) c hval
    let select := useAddressPair j k hjk
    let P := loadedControlledPreparation v select split tr Ref
    let U := preparePhysicalBellRead v 8 (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hLoad := loadedControlledPreparation_unitary v select split tr (Ref := Ref)
    have hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
      constructor
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.1
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
      · ext a b
        have hp := congrArg (fun D => D a b) hLoad.2
        by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    have hU := preparePhysicalBellRead_unitary v 8 (Equiv.refl _) P hP
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
  | direct d =>
    let n := 5 - (d : ℕ)
    let basis : MeasurementBasis := if d = 0 then .x else .z
    let P := lastPacketPreparation v n Ref
    let U := preparePhysicalDirectRead v basis (Equiv.refl _) P
    dsimp only [loadedNativeUseRound, physicalBellUseRound, physicalDirectUseRound]
    have hU := preparePhysicalDirectRead_unitary v basis (Equiv.refl _) P
      (lastPacketPreparation_unitary v n)
    constructor
    · ext a b
      have hp := congrArg (fun D => D a b) hU.1
      change (Uᴴ * U) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp
    · ext a b
      have hp := congrArg (fun D => D a b) hU.2
      change (U * Uᴴ) a b = _
      by_cases h : a = b <;> simpa only [Matrix.one_apply, h, if_true, if_false] using hp

/-- The actual ten-cut physical placement preserves unitarity, including the
literal prelude CNOTs and adjoining arbitrary future reference registers. -/
theorem nativeUsePlacedPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  unfold nativeUsePlacedPrepare
  dsimp only
  exact nativeUseUnitary_submatrix _ _ _
    (nativeUseLoadedPrepare_unitary (Ref := NativeUseCutSpectators v split tr s Ref)
      (Out := Unit) v split tr (Equiv.refl _) (nativeUseLayerGroup s) default default 0)

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- All 140 concrete addressed preparations are two-sided unitaries, with
the entire untouched ciphertext included in their reference. -/
theorem nativeUseLayerPrepare_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    let W := nativeUseLayerPrepare (Ref := Ref) v split tr k
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  unfold nativeUseLayerPrepare
  dsimp only
  exact nativeUseUnitary_submatrix _ _ _
    (nativeUsePlacedPrepare_unitary (Ref := NativeUseLayerSpectators v split tr k Ref)
      v split tr (nativeUseLayerAddress k).2)

end QSampVerif.CCZInjection
