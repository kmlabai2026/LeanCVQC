import Theorems.Lem_QSampVerif_CCZNativeLocalPadAssembly
import Theorems.Lem_QSampVerif_CCZNativeControlledPadMatrix
import Theorems.Lem_QSampVerif_CCZNativeControlledOutputPads
import Theorems.Lem_QSampVerif_CCZNativeFreshKeyStability

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode GardenHose Distillation
open scoped Matrix Kronecker Classical

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private def appendPackets (v m n : ℕ) :
    (RegisterBasis v m × RegisterBasis v n) ≃ RegisterBasis v (m+n) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

/-- Reindex the pad matrices when the new lower packet bank is retired. -/
theorem retirePadPackets {W R Ref : Type*} {v m n : ℕ}
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v m) (new : RegisterKeys v n)
    (W₀ : Matrix W W ℂ) (R₀ : Matrix R R ℂ) (T : Matrix Ref Ref ℂ) :
    let E := appendPackets v m n
    let move (x : W × (R × (RegisterBasis v (m+n) × Ref))) :=
      ((E.symm x.2.2.1).2,x.1,x.2.1,(E.symm x.2.2.1).1,x.2.2.2)
    (packetBankPadMatrix π new ⊗ₖ
      (W₀ ⊗ₖ (R₀ ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)))).submatrix move move =
      W₀ ⊗ₖ (R₀ ⊗ₖ (packetBankPadMatrix π (Fin.append old new) ⊗ₖ T)) := by
  dsimp only
  let E := appendPackets v m n
  ext a c
  have h := congrFun (congrFun (packetBankPadMatrix_append π old new) a.2.2.1) c.2.2.1
  change packetBankPadMatrix π old (E.symm a.2.2.1).1 (E.symm c.2.2.1).1 *
    packetBankPadMatrix π new (E.symm a.2.2.1).2 (E.symm c.2.2.1).2 =
    packetBankPadMatrix π (Fin.append old new) a.2.2.1 c.2.2.1 at h
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  change packetBankPadMatrix π new (E.symm a.2.2.1).2 (E.symm c.2.2.1).2 *
    (W₀ a.1 c.1 * (R₀ a.2.1 c.2.1 *
      (packetBankPadMatrix π old (E.symm a.2.2.1).1 (E.symm c.2.2.1).1 * T a.2.2.2 c.2.2.2))) =
      W₀ a.1 c.1 * (R₀ a.2.1 c.2.1 *
        (packetBankPadMatrix π (Fin.append old new) a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2))
  rw [← h]
  ring

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The first addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledZero_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 3
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : CutWord v s × CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 3
  let n : ℕ := 5
  let select := useAddressPair (0 : Fin n) 1 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 0)
  let aux := (originalNativeUseAux p).2 0
  let S := nativeControlledReadKeys split tr aux K 0 1
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 0 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 4 6
  let old : RegisterKeys v 0 := nativeUseBoundaryLowerKeys split tr π p b 3
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 0 1 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 0) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 0 1 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 3 7 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 0) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 3 7 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 0 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 1 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 0 then useControlledEndpoint 0 (tr.symm (false,0))
          else if j.1.val = 1 then useControlledEndpoint 0 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 0 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 0 j) =
        useControlledEndpoint 0 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 0 j).val / 2) = 0 := by
        apply Fin.ext
        change ((0+j.val) / 2) % 3 = 0
        rw [Nat.zero_add, Nat.div_eq_of_lt j.isLt]
      have hb : Fin.ofNat 2 (Fin.natAdd 0 j).val = j := by
        apply Fin.ext
        change (0+j.val) % 2 = j.val
        rw [Nat.zero_add, Nat.mod_eq_of_lt j.isLt]
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 0) (n := 2) (fun i => i.elim0) ?_ j
    intro i
    rw [Fin.append_right]
    exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := appendPackets v 0 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledOne_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 6
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : CutWord v s × CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 6
  let n : ℕ := 4
  let select := useAddressPair (0 : Fin n) 2 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 1)
  let aux := (originalNativeUseAux p).2 1
  let S := nativeControlledReadKeys split tr aux K 0 2
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 1 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 7 3
  let old : RegisterKeys v 2 := nativeUseBoundaryLowerKeys split tr π p b 6
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 0 2 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 1) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 0 2 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 6 4 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 1) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 6 4 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 0 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 2 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 0 then useControlledEndpoint 1 (tr.symm (false,0))
          else if j.1.val = 2 then useControlledEndpoint 1 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 2 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 2 j) =
        useControlledEndpoint 1 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 2 j).val / 2) = 1 := by
        apply Fin.ext
        change ((2+j.val) / 2) % 3 = 1
        have h := j.isLt
        omega
      have hb : Fin.ofNat 2 (Fin.natAdd 2 j).val = j := by
        apply Fin.ext
        change (2+j.val) % 2 = j.val
        have h := j.isLt
        omega
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      have h := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at h
      exact (congrFun h (nativeUseLowerSlot (s := s.castSucc) tr i)).symm
    · intro i
      rw [Fin.append_right]
      exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := appendPackets v 2 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The addressed controlled read uses the actual original sixteen
word pad, both output tracks and the exact working address restoration. -/
theorem nativeUseRoutedControlledTwo_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) :
    let s : Fin 10 := 8
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key : CutWord v s × CutWord v s := G.physicalWordPad v k
    let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
    let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
    let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
    let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let s : Fin 10 := 8
  let n : ℕ := 3
  let select := useAddressPair (1 : Fin n) 2 (by decide)
  let A := NativeUseCutSpectators v split tr s Ref
  let K := nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled 2)
  let aux := (originalNativeUseAux p).2 2
  let S := nativeControlledReadKeys split tr aux K 1 2
  let keys : RegisterKeys v n := fun j => K (useWire (Fin.ofNat 6 j.val))
  let out := fun j => K (useControlledEndpoint 2 j)
  let front := fun j : BellResourceSite (controlledInputSites split tr) => packetData S.1 S.2 j.1
  let keep := fun j : {j // j ∉ Set.range select} => keys j.1
  let future := nativeUseResourceTailPadMatrix v split tr π p 9 1
  let old : RegisterKeys v 4 := nativeUseBoundaryLowerKeys split tr π p b 8
  let R : Matrix A A ℂ := future ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
  let F := loadedControlledPreparation v select split tr A
  let W := preparePhysicalBellRead v 8 (Equiv.refl _) F
  let U := preparePhysicalBellRead v 8 π F
  let E := nativeUseCutLoadEquiv v split tr s Ref
  let G := (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  let row := (Equiv.refl (CutWord v s)).prodCongr G
  let P₀ := (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ
    (packetBankPadMatrix π keys ⊗ₖ R)
  let P₁ := packetBankPadMatrix π out ⊗ₖ (packetBankPadMatrix π keep ⊗ₖ R)
  let key := physicalBellWordPad v 8 S.1 S.2
  have hW : nativeUseRoutedPrepare (Ref := Ref) v split tr s = W.submatrix row E := rfl
  have hU : nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s = U.submatrix row E := by
    unfold nativeUseRoutedClearPrepare
    rw [hW]
    have hRotate : U = W.submatrix ((bellClearWordEquiv v 8 π).prodCongr (Equiv.refl _)) id :=
      preparePhysicalBellRead_clear_rows v 8 π F
    rw [hRotate]
    rfl
  have hKey : keys = activeUseKeys (by decide : n ≤ 6) K := by
    funext j
    apply congrArg (K ∘ useWire)
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  have hSites : packetData S.1 S.2 ∘ controlledInputSites split tr = keys ∘ select := by
    rw [hKey]
    exact activeUseKeys_controlled_live (by decide : n ≤ 6) split tr aux K 1 2 (by decide)
  have hResource : nativeUseResourcePadMatrix v split tr π p (.controlled 2) =
      packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out := by
    rw [nativeUseResourcePadMatrix.eq_2]
    congr 2
    funext j
    exact nativeControlledReadKeys_resource_independent split tr aux (originalNativeUseKeys p) K 1 2 j
  have hP₀ : nativeUsePostPreludePadMatrix v split tr π p b s T = P₀.submatrix E E := by
    unfold nativeUsePostPreludePadMatrix
    ext a c
    have hTail : nativeUseResourceTailPadMatrix v split tr π p 8 2 =
        (packetBankPadMatrix π front ⊗ₖ packetBankPadMatrix π out) ⊗ₖ future := by
      rw [nativeUseResourceTailPadMatrix.eq_2]
      change nativeUseResourcePadMatrix v split tr π p (.controlled 2) ⊗ₖ future = _
      rw [hResource]
    change packetBankPadMatrix π keys a.1 c.1 *
      (nativeUseResourceTailPadMatrix v split tr π p 8 2 a.2.1 c.2.1 *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) = P₀ (E a) (E c)
    rw [congrFun (congrFun hTail a.2.1) c.2.1]
    change packetBankPadMatrix π keys a.1 c.1 *
      (((packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        future a.2.1.2 c.2.1.2) *
        (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)) =
      (packetBankPadMatrix π front a.2.1.1.1 c.2.1.1.1 * packetBankPadMatrix π out a.2.1.1.2 c.2.1.1.2) *
        (packetBankPadMatrix π keys a.1 c.1 *
          (future a.2.1.2 c.2.1.2 * (packetBankPadMatrix π old a.2.2.1 c.2.2.1 * T a.2.2.2 c.2.2.2)))
    ring
  let lower := trackKeys tr out true
  let work := (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,keep)
  have hWork : work = nativeUseRoutedWorkingKeys split tr π p b s := by
    apply (selectedRegister select (Pad (Positions v))).injective
    change (selectedRegister select (Pad (Positions v))) ((selectedRegister select _).symm _) = _
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext j
      rw [selectedRegister_apply_used]
      fin_cases j <;> rfl
    · funext j
      rw [selectedRegister_apply_unused]
      have ha : j.1.val ≠ 1 := fun h => j.2 ⟨0,(Fin.ext h).symm⟩
      have hb : j.1.val ≠ 2 := fun h => j.2 ⟨1,(Fin.ext h).symm⟩
      change K (useWire (Fin.ofNat 6 j.1.val)) =
        K (if j.1.val = 1 then useControlledEndpoint 2 (tr.symm (false,0))
          else if j.1.val = 2 then useControlledEndpoint 2 (tr.symm (false,1))
          else useWire (Fin.ofNat 6 j.1.val))
      rw [if_neg ha,if_neg hb]
  have hNewLower (j : Fin 2) :
      nativeUseRoutedLowerKeys split tr π p b s (Fin.natAdd 4 j) = lower j := by
    have hs : nativeUseLowerSlot (s := s.succ) tr (Fin.natAdd 4 j) =
        useControlledEndpoint 2 (tr.symm (true,j)) := by
      unfold nativeUseLowerSlot
      have ha : Fin.ofNat 3 ((Fin.natAdd 4 j).val / 2) = 2 := by
        apply Fin.ext
        change ((4+j.val) / 2) % 3 = 2
        have h := j.isLt
        omega
      have hb : Fin.ofNat 2 (Fin.natAdd 4 j).val = j := by
        apply Fin.ext
        change (4+j.val) % 2 = j.val
        have h := j.isLt
        omega
      rw [ha,hb]
    unfold nativeUseRoutedLowerKeys lower trackKeys out
    rw [hs]
    rfl
  have hLower : Fin.append old lower = nativeUseRoutedLowerKeys split tr π p b s := by
    funext j
    refine Fin.addCases (m := 4) (n := 2) ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      have h := nativeUsePreGroupKeys_eq_prelude split tr π b (originalNativeUseKeys p) s
      change K = nativeUseBoundaryKeys split tr π b (originalNativeUseKeys p) s.castSucc at h
      exact (congrFun h (nativeUseLowerSlot (s := s.castSucc) tr i)).symm
    · intro i
      rw [Fin.append_right]
      exact (hNewLower i).symm
  have hP₁ : nativeUseRawOutputPadMatrix v split tr π p b s T = P₁.submatrix G G := by
    let outEq := (loadedControlledOutputEquiv v select tr A).symm
    have hm := nativeControlledOutputPadMatrix_relabel v select tr π out keep R
    change P₁.submatrix outEq outEq =
      packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R) at hm
    let B := appendPackets v 4 2
    let move (x : NativeUseRegister v split tr s.succ Ref) :=
      ((B.symm x.2.2.1).2,x.1,x.2.1,(B.symm x.2.2.1).1,x.2.2.2)
    have hMoved :
        (packetBankPadMatrix π lower ⊗ₖ (packetBankPadMatrix π work ⊗ₖ R)).submatrix move move =
          packetBankPadMatrix π work ⊗ₖ (future ⊗ₖ (packetBankPadMatrix π (Fin.append old lower) ⊗ₖ T)) :=
      retirePadPackets π old lower (packetBankPadMatrix π work) future T
    have he : P₁.submatrix G G = (P₁.submatrix outEq outEq).submatrix move move := rfl
    rw [he,hm,hMoved,hWork,hLower]
    rfl
  let phase := ∑ j, let t := (cnotPadUpdate (S.1 j) (S.2 j)).1; t.x ⬝ᵥ t.z
  have h := nativeLoadedControlled_clearPadMatrix_transport v select split tr π S.1 S.2 out keys R hSites
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at h
  have hp := nativePadTransport_place W U P₀ P₁ key phase E G h
  refine ⟨phase,?_⟩
  rw [hU,hW,hP₀,hP₁]
  exact hp

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All three placed controlled cuts transport the original pads with the
complete two-track output and exact verifier word. -/
theorem nativeUsePlacedControlled_pad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (c : Fin 3) :
    let s : Fin 10 := ![3,6,8] c
    let G := nativeUseLayerGroup s
    let k := nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) G
    let key := G.physicalWordPad v k
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  fin_cases c
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 3 T _
      (nativeUseRoutedControlledZero_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 6 T _
      (nativeUseRoutedControlledOne_pad_transport v split tr π p b T)
  · exact nativeUsePlacedPadTransport_of_raw v split tr π p b 8 T _
      (nativeUseRoutedControlledTwo_pad_transport v split tr π p b T)

end QSampVerif.CCZInjection
