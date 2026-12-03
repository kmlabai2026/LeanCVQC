import Theorems.Lem_QSampVerif_CCZNativeLayerBareLayout
import Theorems.Lem_QSampVerif_CCZNativeControllerTape

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical MatrixOrder ComplexOrder

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The deterministic decode in each of the original 140 addressed
measurements, with only its original measured-word coordinate change. -/
noncomputable def nativeUseLayerBareDecode (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Fin (14*10)) (w : W v k) :
    Option (NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress k).2)) :=
  nativeUseDecodeWord v π (nativeUseLayerGroup (nativeUseLayerAddress k).2) (nativeUseLayerWordEquiv v k w)

/-- Decoding an original word gives exactly the compatible-fiber label
used in the complete original pad replay. -/
theorem nativeUseLayerBareDecode_compatible (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (r w : W v k) :
    w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k r ↔
      nativeUseLayerBareDecode v π k w = some
        (nativeUseLabel (b (nativeUseLayerAddress k).1) (nativeUseLayerGroup (nativeUseLayerAddress k).2)) :=
  (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k r w).trans
    (nativeUseGroupAcceptSet_mem_iff_decode v π _ _ _)

/-- The native layer changes one addressed decoded slot at a time. -/
noncomputable def nativeUseLayerRecordUpdate (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (label : NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress k).2)) :
    Fin 14 → UseDecodedRecord :=
  let a := nativeUseLayerAddress k
  Function.update b a.1 (nativeUseRecordUpdate (b a.1) a.2 label)

/-- All fourteen native invocations share one adaptive
resource-on-demand quantum instrument with the original typed reports. -/
noncomputable def nativeUseLayerBarePlan {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → k+h ≤ 14*10 → (Fin 14 → UseDecodedRecord) →
      NativePlainPlan (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) k h
  | _, 0, _, _ => PUnit.unit
  | k, h+1, hK, prior =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    (nativeUseLayerBarePrepare v split tr π prior j,fun w =>
      (nativeUseLayerBareDecode v π j w).map fun label =>
        let new := nativeUseLayerRecordUpdate prior j label
        (nativeUseLayerBareCorrection v split tr new j,nativeUseLayerBarePlan v split tr π (k+1) h (by omega) new))

theorem nativeUseLayerBarePlan_bounded {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 14*10)
    (prior : Fin 14 → UseDecodedRecord) :
    nativePlainPlanBounded (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref) k h
      (nativeUseLayerBarePlan v split tr π k h hK prior) := by
  induction h generalizing k prior with
  | zero => trivial
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    rw [nativeUseLayerBarePlan,nativePlainPlanBounded]
    refine ⟨le_of_eq (nativeUseLayerBarePrepare_isometry v split tr π prior j), fun w => ?_⟩
    dsimp only
    cases nativeUseLayerBareDecode v π j w with
    | none => trivial
    | some label =>
      let new := nativeUseLayerRecordUpdate prior j label
      exact ⟨le_of_eq (nativeUseLayerBareCorrection_isometry v split tr new j), ih (k+1) (by omega) new⟩

/-- The complete adaptive native suffix on the joint reduced register
has unit trace budget. This includes entanglement between all invocations
and does not require low-weight shifted measurement histories. -/
theorem nativeUseLayerBarePlan_mass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) (hK : k+h ≤ 14*10)
    (prior : Fin 14 → UseDecodedRecord) (masks : ∀ j, W v j)
    (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    nativePlainPlanMass (nativeUseLayerGroupWidth v) (fun j => NativeUseLayerBareRegister v j Ref)
      effect masks k h (nativeUseLayerBarePlan v split tr π k h hK prior) ψ ≤ nativePlainMass ψ :=
  nativePlainPlanMass_le _ _ effect masks hEffect k h _ (nativeUseLayerBarePlan_bounded v split tr π k h hK prior) ψ

end QSampVerif.CCZInjection
