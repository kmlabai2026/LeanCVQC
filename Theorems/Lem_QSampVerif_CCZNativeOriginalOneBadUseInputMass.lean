import Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryInitialMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadBareInput
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadAdaptiveHigh

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev Good := NativeUseOtherInvocations
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The original one-bad child product has exactly the incoming bad
child's norm. The unchanged thirteen authenticated children are
independent and normalized in their original clear charts. -/
theorem originalNodeOneBadChildColumn_weight {v : ℕ} (bad : Fin 14) (magic : CoordinateTriple v → ℂ) :
    nativePlainMass (fun x => originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) x ()) = nativePlainMass magic := by
  let good : RegisterBasis v 3 → ℂ := authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  let f (i : Fin 14) (r : RegisterBasis v 3) := if i = bad then magic r else good r
  have hTerm (x : Children v) : (∏ i : Fin 14, f i (x i)) =
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) x () := by
    rw [Fintype.prod_eq_mul_prod_compl bad]
    rw [Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad)]
    simp only [f,if_pos rfl,originalNodeOneBadChildColumn,mul_one]
    apply congrArg (magic (x bad) * ·)
    exact Finset.prod_congr rfl fun i _ => if_neg i.2
  let w (i : Fin 14) (r : RegisterBasis v 3) := ‖f i r‖ ^ 2
  have hGood (i : Good bad) : (∑ r, w i r) = 1 := by
    simp only [w,f,if_neg i.2]
    exact authenticatedMagicColumn_weight _ _
  have hOther : (∏ i ∈ ({bad}ᶜ : Finset (Fin 14)), ∑ r : RegisterBasis v 3, w i r) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact hGood ⟨i,by simpa using hi⟩
  unfold nativePlainMass
  calc
    _ = ∑ x : Children v, ∏ i : Fin 14, w i (x i) := Finset.sum_congr rfl fun x _ => by
      dsimp only
      rw [← hTerm,norm_prod,← Finset.prod_pow]
    _ = ∏ i : Fin 14, ∑ r : RegisterBasis v 3, w i r := (Fintype.prod_sum w).symm
    _ = _ := by
      rw [Fintype.prod_eq_mul_prod_compl bad,hOther,mul_one]
      simp only [w,f,eq_self,if_true]

/-- The one-bad original local use input coefficient in the physical
encoder's flagged-coordinate chart. -/
noncomputable def originalNodeOneBadUseCoefficient (v : ℕ) (bad : Fin 14)
    (a : CoordinateTriple v) (d : NativeUseOtherData bad) (_ : Unit) : ℂ :=
  encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad
    (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6) l d t) a ()

/-- The exact normalized prepared original node supplies the one-bad
input of the high injection theorem, with no weight loss. -/
theorem originalNodeOneBadUseCoefficient_weight {v : ℕ} (bad : Fin 14) (magic : CoordinateTriple v → ℂ) :
    nativePlainMass (nativeUseOneBadBareInput v bad magic (originalNodeOneBadUseCoefficient v bad)) = nativePlainMass magic := by
  have h := originalNodeBareWorkingColumn_oneBad v bad magic (fun _ : Unit => (1 : ℂ))
  simp only [mul_one] at h
  change originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1)) =
    nativeUseOneBadBareInput v bad magic (originalNodeOneBadUseCoefficient v bad) at h
  rw [← h]
  have hUnit (u : Children v) (r : Unit) : originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u r =
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u () := by cases r; rfl
  rw [show originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) =
    (fun u (_ : Unit) => originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u ()) from funext fun u => funext (hUnit u),
    CCZGlobalPreparationLayout.originalNodeBareWorkingColumn_weight,originalNodeOneBadChildColumn_weight]

/-- The same original input carries an arbitrary undecomposed passive
amplitude through the one-bad physical use decomposition. -/
theorem originalNodeOneBadUseCoefficient_input {v : ℕ} {R : Type*} (bad : Fin 14)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ) :
    originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η) =
      nativeUseOneBadBareInput v bad magic (fun a d r => η r * originalNodeOneBadUseCoefficient v bad a d ()) := by
  rw [originalNodeBareWorkingColumn_oneBad]
  apply congrArg (nativeUseOneBadBareInput v bad magic)
  funext a d r
  unfold originalNodeOneBadUseCoefficient encodeTrapCoordinate oneBadOuterLogicalInput encodeThree
  simp only [Finset.mul_sum,mul_left_comm (η r),mul_comm (η r) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6),mul_ite,mul_zero]

/-- The cut used by the early-use first-high bound is exactly the
original clear physical use row with the independently retained
terminal working and lower pad tables. -/
theorem originalNodeOneBadUseAcceptedTrace_eq {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (G : Matrix O (NativeUseLayerRegister v split tr (14*10) R) ℂ) :
    let N := 14*10
    let L := Fin 14 → Fin 3 → Report v × Report v
    let D := Fin 14 → UseDiscardedPads (Report v × Report v)
    let ξ := originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)
    nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic (originalNodeOneBadUseCoefficient v bad) η G =
      ∑ b : Fin 14 → UseDecodedRecord,
        ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
          (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N,
          let ψ := nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
          ((Fintype.card L : ℝ)⁻¹ * (Fintype.card D : ℝ)⁻¹) *
            ∑ l : L, ∑ d : D, nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ)) := by
  intro N L D ξ
  unfold nativeUseOneBadInjectionAcceptedTrace
  rw [← originalNodeOneBadUseCoefficient_input]
  rfl

/-- At a first high original use read, the actual physical accepted
use trace has the checked trap zero and the uniform carried reference
charge. The flagged child is the actual arbitrary physical input. -/
theorem originalNodeOneBadUseFirstHigh_physical {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (G : Matrix O (NativeUseLayerRegister v split tr (14*10) R) ℂ)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn decoder = some (.inl j))
    (hMagic : nativePlainMass magic ≤ 1) :
    let N := 14*10
    let L := Fin 14 → Fin 3 → Report v × Report v
    let D := Fin 14 → UseDiscardedPads (Report v × Report v)
    let ξ := originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)
    (∑ b : Fin 14 → UseDecodedRecord,
        ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
          (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N,
          let ψ := nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
          ((Fintype.card L : ℝ)⁻¹ * (Fintype.card D : ℝ)⁻¹) *
            ∑ l : L, ∑ d : D, nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))) ≤
      if (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn decoder (.inl j)).map π.symm.toEmbedding ⊆
        (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked then
        refMass (nativeUseLayerTerminalReference v split tr η) G else 0 := by
  intro N L D ξ
  rw [← originalNodeOneBadUseAcceptedTrace_eq split tr π raw bad q magic η G]
  exact nativeUseOneBadInjection_firstHigh_ref_le v split tr π raw bad q magic (originalNodeOneBadUseCoefficient v bad) η G
    syn decoder j hFirst (by rwa [originalNodeOneBadUseCoefficient_weight])

end QSampVerif.TriorthogonalCCZ
