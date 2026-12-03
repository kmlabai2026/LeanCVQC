import Theorems.Lem_QSampVerif_CCZNativeFreshKeyStability
import Theorems.Lem_QSampVerif_CCZNativeLocalPadAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard on working wire 1 loads its original Bell pair.
The outgoing right endpoint pad replaces the consumed data pad. -/
theorem nativeUseRoutedHadamardOne_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 2
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 1)
    let left := (originalNativeUseAux p).1 1
    let key : CutWord v s × CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 1)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 2
  let n : ℕ := 5
  let i : Fin n := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 1)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 1
  let right := originalNativeUseKeys p (useHadamardEndpoint 1)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 3 7 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 2 8 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 3 7 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 1) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 3 7 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 2 8 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 2) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 1) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 1
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 1 := fun e => hj (Fin.ext e)
        change K (if j.val = 1 then useHadamardEndpoint 1 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 2 := by
      funext j
      exact Fin.elim0 j
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardZero_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 0
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 0)
    let left := (originalNativeUseAux p).1 0
    let key : CutWord v s × CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 5)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 0
  let n : ℕ := 6
  let i : Fin n := 5
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 0)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 0
  let right := originalNativeUseKeys p (useHadamardEndpoint 0)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 1 9 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 0 10 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 1 9 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 0) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 1 9 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 0 10 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 1 9 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 0) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 0) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 0
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 5 := fun e => hj (Fin.ext e)
        change K (if j.val = 5 then useHadamardEndpoint 0 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 0 := by
      funext j
      exact Fin.elim0 j
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardTwo_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 4
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 2)
    let left := (originalNativeUseAux p).1 2
    let key : CutWord v s × CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 1)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 4
  let n : ℕ := 5
  let i : Fin n := 1
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 2)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 2
  let right := originalNativeUseKeys p (useHadamardEndpoint 2)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 5 5 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 4 6 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 5 5 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 2) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 5 5 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 4 6 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 5 5 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 4) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 2) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 2
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 1 := fun e => hj (Fin.ext e)
        change K (if j.val = 1 then useHadamardEndpoint 2 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 4 := by
      funext j
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr j)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed Hadamard transports the originally loaded Bell pair and its working pad. -/
theorem nativeUseRoutedHadamardThree_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 9
    let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 3)
    let left := (originalNativeUseAux p).1 3
    let key : CutWord v s × CutWord v s :=
      physicalBellWordPad v 1 (fun _ => K (useWire 2)) (fun _ => left)
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 9
  let n : ℕ := 3
  let i : Fin n := 2
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.hadamard 3)
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let left := (originalNativeUseAux p).1 3
  let right := originalNativeUseKeys p (useHadamardEndpoint 3)
  let R : Matrix A A ℂ := nativeUseResourceTailPadMatrix v split tr π p 10 0 ⊗ₖ
    (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) ⊗ₖ T)
  let F := loadedHadamardPreparation v n i A
  let W := preparePhysicalBellRead v 1 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 1 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let S := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr S
  let P₀ := packetPairPadMatrix v π left right ⊗ₖ (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π (Function.update keys i right) ⊗ₖ R
  let key := physicalBellWordPad v 1 (fun _ => keys i) (fun _ => left)
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 1 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 1 π F
    rw [hRotate]
    rfl
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 9 1 =
        packetPairPadMatrix v π left right ⊗ₖ nativeUseResourceTailPadMatrix v split tr π p 10 0 := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.hadamard 3) ⊗ₖ
        nativeUseResourceTailPadMatrix v split tr π p 10 0 = _
      rw [nativeUseResourcePadMatrix.eq_1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 9 1 a.2.1 c.2.1 *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      ((packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        nativeUseResourceTailPadMatrix v split tr π p 10 0 a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
          T a.2.2.2 c.2.2.2)) =
      packetPairPadMatrix v π left right a.2.1.1 c.2.1.1 *
        (packetBankPadMatrix π keys a.1 c.1 *
          (nativeUseResourceTailPadMatrix v split tr π p 10 0 a.2.1.2 c.2.1.2 *
            (packetBankPadMatrix π (nativeUseBoundaryLowerKeys split tr π p b 9) a.2.2.1 c.2.2.1 *
              T a.2.2.2 c.2.2.2)))
    ring
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix S S := by
    have hWork : nativeUseRoutedWorkingKeys split tr π p b s = Function.update keys i right := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        change K (useHadamardEndpoint 3) = right
        exact nativeUsePreGroupKeys_freshHadamard split tr π b (originalNativeUseKeys p) 3
      · rw [Function.update_of_ne hj]
        have hval : j.val ≠ 2 := fun e => hj (Fin.ext e)
        change K (if j.val = 2 then useHadamardEndpoint 3 else useWire (Fin.ofNat 6 j.val)) =
          K (useWire (Fin.ofNat 6 j.val))
        rw [if_neg hval]
    have hLower : nativeUseRoutedLowerKeys split tr π p b s =
        nativeUseBoundaryLowerKeys split tr π p b 9 := by
      funext j
      have he := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at he
      exact congrFun he (nativeUseLowerSlot tr j)
    unfold nativeUseRawOutputPadMatrix
    rw [hWork,hLower]
    rfl
  let phase := ∑ j : Fin 1, let k := (cnotPadUpdate (keys i) left).1; k.x ⬝ᵥ k.z
  have h := nativeLoadedHadamard_clearPadMatrix_transport v n π i left right keys R
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E S h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every native Hadamard cut transports its original before and after
boundary pads along the same measured word used by the verifier. -/
theorem nativeUsePlacedHadamard_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (h : Fin 4) :
    let s : Fin 10 := ![0,2,4,9] h
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases h
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 0 T _
      (nativeUseRoutedHadamardZero_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 2 T _
      (nativeUseRoutedHadamardOne_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 4 T _
      (nativeUseRoutedHadamardTwo_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 9 T _
      (nativeUseRoutedHadamardThree_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection
