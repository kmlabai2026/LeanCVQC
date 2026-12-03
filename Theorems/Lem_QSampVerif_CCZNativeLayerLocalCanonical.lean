import Theorems.Lem_QSampVerif_CCZNativeLayerProductReplay
import Theorems.Lem_QSampVerif_CCZNativeLayerTrapRejection

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev G (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- One invocation remains clear-encoded with its actual current resource
and retired packet factors, up to its own accumulated branch scalar. -/
def NativeUseLocalCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (ψ : P v split tr s → ℂ) : Prop :=
  ∃ c : ℂ, ∃ φ : Qubits (nativeUseWorkingCount s) → Unit → ℂ,
    ψ = c • nativeUseClearBoundary v split tr b s φ

private theorem canonical_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (e : s = t) (ψ : P v split tr s → ℂ)
    (h : NativeUseLocalCanonical v split tr b s ψ) :
    NativeUseLocalCanonical v split tr b t (ψ ∘ cast (congrArg (P v split tr) e.symm)) := by
  cases e
  exact h

private theorem groupAvoidsTrap_cast (v : ℕ) (π : Equiv.Perm (Positions v)) {g h : NativeUseGroup}
    (e : g = h) (q : G v g × G v g) :
    nativeUseGroupAvoidsTrap v π h
      (((Equiv.cast (congrArg (G v) e)).prodCongr (Equiv.cast (congrArg (G v) e))) q) ↔
      nativeUseGroupAvoidsTrap v π g q := by
  cases e
  rfl

/-- The addressed tensor component is the exact local measured row. -/
theorem nativeUseLayerProductAdvance_active (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (w : W v k) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    nativeUseLayerProductAdvance v split tr π b k z w i =
      (measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
        (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ
          (z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_before k).symm)))) ∘
        cast (congrArg (P v split tr) (nativeUseLayerStage_after k)) := by
  dsimp only
  funext x
  unfold nativeUseLayerProductAdvance
  rw [dif_pos rfl]
  rfl

/-- A physical cut on any other invocation, including the flagged bad one,
does not alter this selected good invocation's canonical state. -/
theorem nativeUseLayerProduct_idleCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (w : W v k) (j : Fin 14)
    (hOther : j ≠ (nativeUseLayerAddress k).1)
    (hState : NativeUseLocalCanonical v split tr (b j) (nativeUseLayerStage k j) (z j)) :
    NativeUseLocalCanonical v split tr (b j) (nativeUseLayerStage (k.val+1) j)
      (nativeUseLayerProductAdvance v split tr π b k z w j) := by
  have hNext :
      nativeUseLayerProductAdvance v split tr π b k z w j =
        z j ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_other k j hOther)) := by
    funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg hOther]
    rfl
  rw [hNext]
  exact canonical_cast v split tr (b j) (nativeUseLayerStage_other k j hOther).symm (z j) hState

/-- The actual placed low-weight step preserves the canonical state of
the active invocation, with no assumptions on the spectator invocations. -/
theorem nativeUseLayerProduct_activeCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (q : W v k × W v k) (w : W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q)
    (hState : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress k).1)
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    let i := (nativeUseLayerAddress k).1
    NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i) := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_before k).symm)
  have hOld : NativeUseLocalCanonical v split tr (b i) s.castSucc input :=
    canonical_cast v split tr (b i) (nativeUseLayerStage_before k) (z i) hState
  obtain ⟨c,φ,hφ⟩ := hOld
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hLow' := (nativeUseLayerWordEquiv_lowWeight v k q).2 hLow
  have hs := nativeUseClearStep v split tr π (b i) s φ q' (E w) hWord hLow'
  let F := measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)
  have hF : NativeUseLocalCanonical v split tr (b i) s.succ F := by
    refine ⟨c * nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) q' (E w),
      nativeUseGroupedLogicalStep (b i) s φ,?_⟩
    unfold F
    rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
    rw [hShift,hs,smul_smul]
  rw [nativeUseLayerProductAdvance_active]
  exact canonical_cast v split tr (b i) (nativeUseLayerStage_after k).symm F hF

/-- A checked trap in a good selected invocation zeros that invocation's
complete physical row, even if an earlier exceptional invocation had an
arbitrary high-weight history. -/
theorem nativeUseLayerProduct_activeTrapZero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (q : W v k × W v k) (w : W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q)
    (hState : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress k).1)
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    nativeUseLayerProductAdvance v split tr π b k z (w+q.1) (nativeUseLayerAddress k).1 = 0 := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (P v split tr) (nativeUseLayerStage_before k).symm)
  have hOld : NativeUseLocalCanonical v split tr (b i) s.castSucc input :=
    canonical_cast v split tr (b i) (nativeUseLayerStage_before k) (z i) hState
  obtain ⟨c,φ,hφ⟩ := hOld
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hTrap' : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q' :=
    mt (groupAvoidsTrap_cast v π (nativeUseLayerGroup_eq_local k) q).1 hTrap
  have hs := nativeUseClearStep_trap_zero v split tr π (b i) s φ q' (E w) hWord hTrap'
  have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
  rw [nativeUseLayerProductAdvance_active]
  change (measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)) ∘ _ = 0
  rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul,hShift,hs,smul_zero]
  rfl

end QSampVerif.CCZInjection
