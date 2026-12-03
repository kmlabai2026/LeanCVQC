import Theorems.Lem_QSampVerif_CCZOneBadLayerBareReference
import Theorems.Lem_QSampVerif_CCZOneBadPhysicalKraus

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1400000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical

private abbrev B (v : ℕ) (s : Fin 11) := NativeUseBareRegister v s Unit
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

private noncomputable def encodedMagicData (v : ℕ) (d : Qubits 3) (x : B v 0) : ℂ :=
  encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) (nativeUseMagicDataColumn d) x.1 ()

private theorem goodColumn_futureTensor (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (d : Qubits 3)
    {s : Fin 11} (e : s = 0) :
    nativeUseLocalTrajectoryColumn v split tr b (nativeUseMagicDataColumn d) s =
      nativeUseFutureTensor v split tr b s (encodedMagicData v d ∘ cast (congrArg (B v) e)) := by
  subst s
  funext x
  unfold nativeUseFutureTensor nativeUseLocalTrajectoryColumn nativeUseClearBoundary
  change nativeUseClearResourceTail v split tr b 0 10 x.2.1 * (1 : ℂ) *
      encodedMagicData v d (nativeUseForgetFuture v split tr 0 x) =
    nativeUseClearResourceTail v split tr b 0 10 x.2.1 * encodedMagicData v d (nativeUseForgetFuture v split tr 0 x)
  rw [mul_one]

private theorem nativeUseFutureTensor_initial_cast (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    {s : Fin 11} (e : s = 0) (φ : B v 0 → ℂ) :
    nativeUseFutureTensor v split tr b 0 φ ∘ cast (congrArg (P v split tr) e) =
      nativeUseFutureTensor v split tr b s (φ ∘ cast (congrArg (B v) e)) := by
  cases e
  rfl

/-- The bare source column is independent of the unused resource
choices and may contain arbitrarily corrupted flagged magic. -/
noncomputable def nativeUseOneBadBareColumn (v : ℕ) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (a : CoordinateTriple v × NativeUseOtherData bad) (i : Fin 14) (x : B v (nativeUseLayerStage 0 i)) : ℂ :=
  let w := cast (congrArg (B v) (nativeUseLayerStage_initial i)) x
  if hi : i = bad then nativeUseBadMagicSupply v magic w a.1 else encodedMagicData v (a.2 ⟨i,hi⟩) w

private theorem nativeUseOneBadInputColumn_futureTensor (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (magic : CoordinateTriple v → ℂ) (a : CoordinateTriple v × NativeUseOtherData bad)
    (i : Fin 14) :
    nativeUseOneBadInputColumns v split tr b bad (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2 i =
      nativeUseFutureTensor v split tr (b i) (nativeUseLayerStage 0 i) (nativeUseOneBadBareColumn v bad magic a i) := by
  by_cases hi : i = bad
  · subst i
    unfold nativeUseOneBadInputColumns nativeUseOneBadBareColumn nativeUseOneBadMagicColumn
    simp only [cast_eq]
    exact nativeUseFutureTensor_initial_cast v split tr (b bad) (nativeUseLayerStage_initial bad)
      (fun x => nativeUseBadMagicSupply v magic x a.1)
  · unfold nativeUseOneBadInputColumns nativeUseOneBadBareColumn
    simp only [dif_neg hi]
    exact goodColumn_futureTensor v split tr (b i) (a.2 ⟨i,hi⟩) (nativeUseLayerStage_initial i)

/-- A jointly entangled input with one flagged physical magic supply,
in the bare source register where no future resource is yet present. -/
noncomputable def nativeUseOneBadBareInput {Ref : Type*} (v : ℕ) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Ref → ℂ)
    (x : NativeUseLayerBareRegister v 0 Ref) : ℂ :=
  ∑ a : CoordinateTriple v × NativeUseOtherData bad,
    (∏ i : Fin 14, nativeUseOneBadBareColumn v bad magic a i (x.1 i)) * φ a.1 a.2 x.2

/-- The actual original input product expansion and the normalized
on-demand representation are identical at every decoded refinement. -/
theorem nativeUseOneBadBareInput_loads {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (magic : CoordinateTriple v → ℂ) (φ : CoordinateTriple v → NativeUseOtherData bad → Ref → ℂ) :
    let z (a : CoordinateTriple v × NativeUseOtherData bad) :=
      nativeUseOneBadInputColumns v split tr b bad (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
    nativeUseLayerFutureTensor v split tr b 0 (nativeUseOneBadBareInput v bad magic φ) =
      ∑ a : CoordinateTriple v × NativeUseOtherData bad, nativeUseLayerProductState v split tr 0 (z a) (φ a.1 a.2) := by
  dsimp only
  funext x
  simp only [Finset.sum_apply,nativeUseLayerProductState,nativeUseOneBadInputColumn_futureTensor]
  unfold nativeUseLayerFutureTensor nativeUseOneBadBareInput
  simp only [nativeUseFutureTensor,Finset.prod_mul_distrib,Finset.mul_sum,nativeUseLayerForgetFuture,
    nativeUseForgetFuture,mul_assoc]

/-- Adding a separate ciphertext reference changes only its scalar
factor in the bare physical input of the flagged branch. -/
theorem nativeUseOneBadBareInput_mulRef {Ref : Type*} (v : ℕ) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (x : NativeUseLayerBareRegister v 0 Ref) :
    nativeUseOneBadBareInput v bad magic (fun a d r => aux r * φ a d ()) x =
      aux x.2 * nativeUseOneBadBareInput v bad magic φ (nativeUseLayerBareMapRef v 0 (fun _ => ()) x) := by
  unfold nativeUseOneBadBareInput nativeUseLayerBareMapRef
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

/-- Every unflagged initial column is physically canonical, for all
choices of the independent flagged magic and data amplitudes. -/
theorem nativeUseOneBadInputColumns_good (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (magic : CoordinateTriple v → ℂ) (a : CoordinateTriple v × NativeUseOtherData bad)
    (i : Fin 14) (hi : i ≠ bad) :
    NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage 0 i)
      (nativeUseOneBadInputColumns v split tr b bad (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2 i) := by
  unfold nativeUseOneBadInputColumns
  rw [dif_neg hi]
  exact ⟨1,_,by rw [one_smul]; rfl⟩

end QSampVerif.CCZInjection
