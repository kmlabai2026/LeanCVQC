import Theorems.Lem_QSampVerif_CCZNativeLocalPadAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first direct read's literal addressed matrix transports the original
working prefix, unconsumed fresh resources, retired pads and workspace. -/
theorem nativeUseRoutedDirectX_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 1
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 0)
    let key : CutWord v s × CutWord v s := directWordPad v .x (K (useWire 5))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 0)
  let keys : RegisterKeys v 6 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 2 8 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) ⊗ₖ T)
  let F := lastPacketPreparation v 5 A
  let W := preparePhysicalDirectRead v .x (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .x π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .x (K (useWire 5))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .x π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 1 9 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 2 8 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 0) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 2 8 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 1) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 1 := by
      funext i
      exact Fin.elim0 i
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := (K (useWire 5)).x ⬝ᵥ (K (useWire 5)).z
  have h := nativeLoadedDirect_clearPadMatrix_transport v 5 π .x keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.x = .x then phase else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_pos rfl] at h
  have hp := nativePadTransport_place W U P₀ P₁ att phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Z read retains the original pad on every surviving packet. -/
theorem nativeUseRoutedDirectFirstZ_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 5
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 1)
    let key : CutWord v s × CutWord v s := directWordPad v .z (K (useWire 4))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 5
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 1)
  let keys : RegisterKeys v 5 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 6 4 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 5) ⊗ₖ T)
  let F := lastPacketPreparation v 4 A
  let W := preparePhysicalDirectRead v .z (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .z π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .z (K (useWire 4))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .z π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 5 5 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 6 4 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 1) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 6 4 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 5) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 5 := by
      funext i
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr i)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  have h := nativeLoadedDirect_clearPadMatrix_transport v 4 π .z keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.z = .x then
      (K (useWire 4)).x ⬝ᵥ (K (useWire 4)).z else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_neg (show MeasurementBasis.z ≠ .x from fun h => MeasurementBasis.noConfusion h)] at h
  have hp := nativePadTransport_place W U P₀ P₁ att 0 E S h
  refine ⟨0,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Z read retains the original pad on every surviving packet. -/
theorem nativeUseRoutedDirectSecondZ_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 7
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 2)
    let key : CutWord v s × CutWord v s := directWordPad v .z (K (useWire 3))
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let R := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)
    let U := W.submatrix R id
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 7
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.direct 2)
  let keys : RegisterKeys v 4 := fun j => K (useWire (Fin.ofNat 6 j.val))
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 8 2 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 7) ⊗ₖ T)
  let F := lastPacketPreparation v 3 A
  let W := preparePhysicalDirectRead v .z (Equiv.refl _) F
  let U := preparePhysicalDirectRead v .z π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetBankPadMatrix π keys ⊗ₖ R
  let P₁ := packetBankPadMatrix π (keys ∘ Fin.castSucc) ⊗ₖ R
  let att := directWordPad v .z (K (useWire 3))
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : (nativeUseRoutedPrepare (Ref := Ref) v split tr s).submatrix
      ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id =
      U.submatrix row E := by
    rw [hW]
    have hRotate : U = W.submatrix ((directClearWordEquiv v π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalDirectRead_clear_rows v .z π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 7 3 =
        (1 : Matrix Unit Unit ℂ) ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 8 2 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.direct 2) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 8 2 = _
      rw [nativeUseResourcePadMatrix.eq_3]
      ext ⟨a,x⟩ ⟨d,y⟩
      have h : a = d := Subsingleton.elim (α := Unit) _ _
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, h, if_true, one_mul]
    have hUnit : a.2.1.1 = c.2.1.1 := Subsingleton.elim (α := Unit) _ _
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 7 3 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 7) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    have hTailEntry := congrFun (congrFun hTail a.2.1) c.2.1
    rw [hTailEntry]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hUnit, if_true, one_mul]
    rfl
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = keys ∘ Fin.castSucc := by
      funext i
      rfl
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 7 := by
      funext i
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr i)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  have h := nativeLoadedDirect_clearPadMatrix_transport v 3 π .z keys R
  change W * P₀ = PauliBinary.sign (if MeasurementBasis.z = .x then
      (K (useWire 3)).x ⬝ᵥ (K (useWire 3)).z else 0) •
    ((wordPadMatrix att ⊗ₖ P₁) * U) at h
  rw [if_neg (show MeasurementBasis.z ≠ .x from fun h => MeasurementBasis.noConfusion h)] at h
  have hp := nativePadTransport_place W U P₀ P₁ att 0 E S h
  refine ⟨0,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The three literal direct X/Z/Z cuts transport the exact original pads
used by the verifier and the native packet layout. -/
theorem nativeUsePlacedDirect_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (d : Fin 3) :
    let s : Fin 10 := ![1,5,7] d
    let G := nativeUseLayerGroup s
    let K := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v K
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases d
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 1 T _
      (nativeUseRoutedDirectX_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 5 T _
      (nativeUseRoutedDirectFirstZ_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 7 T _
      (nativeUseRoutedDirectSecondZ_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection
