import Theorems.Lem_QSampVerif_CCZNativeOriginalTape

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private abbrev GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private theorem groupPhysicalPad_cast {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (p : OriginalUsePads v) {g h : NativeUseGroup} (e : g = h) :
    let Q := Equiv.cast (congrArg (GroupWord v) e)
    let M (x : NativeUseGroup) : GroupWord v x × GroupWord v x := x.physicalWordPad v
      (nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) x)
    (Q (M g).1,Q (M g).2) = M h := by
  cases e
  rfl

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- At an addressed local cut, the original chronological tape carries its
literal physical Pauli word, including both flip and phase coordinates. -/
theorem nativeUseOriginalWordPadAt_eq_physical {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (k : Fin (14*10)) :
    let i := (nativeUseLayerAddress k).1
    let g := nativeUseLayerGroup (nativeUseLayerAddress k).2
    let Q := nativeUseLayerWordEquiv v k
    let q := nativeUseOriginalWordPadAt split tr π b p k
    (Q q.1,Q q.2) = g.physicalWordPad v
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g) := by
  dsimp only
  let g := nativeUseLayerGroup k
  let i := (nativeUseLayerAddress k).1
  let M := g.physicalWordPad v
    (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i)) (originalNativeUseAux (p i)) g)
  have h : nativeUseOriginalWordPadAt split tr π b p k = M := by
    unfold nativeUseOriginalWordPadAt
    exact (dif_pos k.isLt).trans (originalUseGroupedPadEquiv_physicalPad split tr π b p k).symm
  rw [h]
  exact groupPhysicalPad_cast split tr π (b i) (p i) (nativeUseLayerGroup_eq_local k)

end QSampVerif.CCZInjection
