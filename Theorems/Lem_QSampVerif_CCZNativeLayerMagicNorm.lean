import Theorems.Lem_QSampVerif_CCZNativeLayerBareNorm
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

private def splitMagicData : Qubits 6 ≃ Qubits 3 × Qubits 3 :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Bool)

private def logicalInputEquiv : NativeUseLayerLogical 0 ≃ NativeUseLayerData × NativeUseLayerData :=
  (Equiv.piCongrRight fun i =>
    (Equiv.cast (congrArg B (nativeUseLayerStage_initial i))).trans splitMagicData).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private theorem magicLayer_reindex {Ref : Type*} (φ : NativeUseLayerData → Ref → ℂ)
    (x : NativeUseLayerLogical 0) (r : Ref) :
    nativeUseLayerLoadMagic φ x r =
      φ (logicalInputEquiv x).2 r * ∏ i : Fin 14,
        (magicState ((logicalInputEquiv x).1 i 0,(logicalInputEquiv x).1 i 1,(logicalInputEquiv x).1 i 2) : ℂ) := by
  let W := nativeUseLayerInitialBits x
  change φ (fun i => ![W i 3,W i 4,W i 5]) r * (∏ i, (magicState (W i 0,W i 1,W i 2) : ℂ)) = _
  have hData : (logicalInputEquiv x).2 = (fun i => ![W i 3,W i 4,W i 5]) := by
    funext i j
    fin_cases j <;> rfl
  rw [hData]
  rfl

/-- Supplying the actual fourteen ideal magic states in the initial six
working qubits preserves the input's mass with arbitrary reference. -/
theorem nativeUseLayerLoadMagic_mass {Ref : Type*} [Fintype Ref]
    (φ : NativeUseLayerData → Ref → ℂ) :
    (∑ x, ∑ r, ‖nativeUseLayerLoadMagic φ x r‖ ^ 2) = ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  let A := NativeUseLayerData
  let E := logicalInputEquiv
  let g (b : Qubits 3) := ‖(magicState (b 0,b 1,b 2) : ℂ)‖ ^ 2
  let gAll (x : A) := ∏ i : Fin 14, g (x i)
  have hG : (∑ x : A, gAll x) = 1 :=
    (Fintype.prod_sum (fun _ : Fin 14 => g)).symm.trans
      (by simp only [g, TriorthogonalCCZ.magicColumn_weight,Finset.prod_const_one])
  rw [← E.symm.sum_comp (fun x => ∑ r, ‖nativeUseLayerLoadMagic φ x r‖ ^ 2)]
  have hReindex (a : A × A) (r : Ref) :
      ‖nativeUseLayerLoadMagic φ (E.symm a) r‖ ^ 2 = ‖φ a.2 r‖ ^ 2 * gAll a.1 := by
    rw [magicLayer_reindex]
    change ‖φ (E (E.symm a)).2 r * (∏ i, (magicState
      ((E (E.symm a)).1 i 0,(E (E.symm a)).1 i 1,(E (E.symm a)).1 i 2) : ℂ))‖ ^ 2 = _
    rw [Equiv.apply_symm_apply]
    simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,gAll,g]
  simp only [hReindex,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.mul_sum,hG,mul_one]

/-- The live complete physical initializer is normalized to the original
data and reference, including all fourteen local magic copies. -/
theorem nativeUseLayerBareEncode_loadMagic_mass {Ref : Type*} [Fintype Ref]
    (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) (φ : NativeUseLayerData → Ref → ℂ) :
    nativePlainMass (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) =
      ∑ a, ∑ r, ‖φ a r‖ ^ 2 := by
  rw [nativeUseLayerBareEncode_initial_mass]
  exact nativeUseLayerLoadMagic_mass φ

end QSampVerif.CCZInjection
