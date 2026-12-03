import Theorems.Lem_QSampVerif_CCZNativeLayerInteractiveHigh
import Theorems.Lem_QSampVerif_CCZPhysicalRawOuterMaskTable

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Q (v k : ℕ) := W v k × W v k
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

private def extendTable (v : ℕ) (h : NativeUseLayerCompleteOuter v) (k : ℕ) : NativeUseLayerOuterCut v k :=
  if hk : k < N then h ⟨k,hk⟩ else ((0,0),0)

private theorem cast_keys_of_table (v : ℕ) (h : NativeUseLayerCompleteOuter v) {k j : ℕ} (e : k = j) :
    cast (congrArg (Q v) e) (extendTable v h k).1 = (extendTable v h j).1 := by
  cases e
  rfl

/-- The Fourier component of a complete attached outer history is
verbatim the original native Fourier table used by the trap splitter. -/
theorem nativeUseLayerCompleteOuterMasks_table (v : ℕ) (h : NativeUseLayerCompleteOuter v)
    (i : Fin N) : nativeUseLayerTapeTable v (nativeUseLayerCompleteOuterMasks v h) i = (h i).1 := by
  have hMask := physicalRawOuterMaskTail_eq_equiv (nativeUseLayerGroupWidth v) (extendTable v h) 0 N
  change nativeUseLayerCompleteOuterMasks v h = _ at hMask
  unfold nativeUseLayerTapeTable
  rw [hMask,Equiv.symm_apply_apply]
  exact (cast_keys_of_table v h (Nat.zero_add (i : ℕ))).trans
    (congrArg Prod.fst (dif_pos i.isLt : extendTable v h i = h i))

private theorem tapeTable_injective (v : ℕ) : Function.Injective (nativeUseLayerTapeTable v) := by
  intro a b h
  let E := (futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 N).symm
  apply E.injective
  funext i
  have hi := congrFun h i
  exact (Equiv.cast (congrArg (Q v) (Nat.zero_add (i : ℕ)))).injective hi

/-- The chronological raw/Pauli tape has exactly the same labels as the
original native report table paired with its Fourier replay tape. -/
noncomputable def nativeUseLayerOuterHistoryEquiv (v : ℕ) :
    NativeUseLayerCompleteOuter v ≃ (Fin 14 → UseRawRecord v) × Masks v where
  toFun h := (nativeUseLayerCompleteOuterRaw v h,nativeUseLayerCompleteOuterMasks v h)
  invFun p i := (nativeUseLayerTapeTable v p.2 i,nativeUseLayerRawTableEquiv v p.1 i)
  left_inv h := by
    funext i
    exact Prod.ext (nativeUseLayerCompleteOuterMasks_table v h i)
      (congrFun ((nativeUseLayerRawTableEquiv v).apply_symm_apply (fun j => (h j).2)) i)
  right_inv p := by
    apply Prod.ext
    · exact (nativeUseLayerRawTableEquiv v).symm_apply_apply p.1
    · apply tapeTable_injective v
      exact funext fun i => nativeUseLayerCompleteOuterMasks_table v _ i

end QSampVerif.CCZInjection
