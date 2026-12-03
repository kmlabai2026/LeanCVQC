import Theorems.Lem_QSampVerif_CCZNativeReadMass
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptedDensity

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical Matrix

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

set_option maxHeartbeats 800000 in
/-- Actual arbitrary-weight plaintext replay with the chosen loaded bank
and fixed decoded refinement is trace-nonincreasing. Both the prefix
input and the terminal effect may retain arbitrary entangled references. -/
theorem nativeUseLayerPlain_suffixMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (effect : ∀ k, (NativeUseLayerRegister v split tr k Ref → ℂ) → ℝ)
    (hEffect : ∀ k ψ, effect k ψ ≤ nativePlainMass ψ)
    (k h : ℕ) (hRange : k+h ≤ 14*10)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    (∑ y : FutureUseOutcomes m R A k h,
      effect (physicalReadPathEnd k h) (loadedSuffixPlain m V U R A k h q y ψ)) ≤ nativePlainMass ψ := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect k ψ) ≤ nativePlainMass ψ
    simpa using hEffect k ψ
  | succ h ih =>
    have hk : k < 14*10 := by omega
    let i : Fin (14*10) := ⟨k,hk⟩
    let Y := ↥(A k (R k))
    let Tail := FutureUseOutcomes m R A (k+1) h
    let cut (w : W v k) := measuredWordSlice (w+q.1.1) *ᵥ (U k *ᵥ ψ)
    let later (z : Y) (y : Tail) :=
      effect (physicalReadPathEnd (k+1) h) (loadedSuffixPlain m V U R A (k+1) h q.2 y (cut z))
    change (∑ p : Y × Tail, later p.1 p.2) ≤ _
    rw [Fintype.sum_prod_type]
    have hLocal : (∑ z : Y, nativePlainMass (cut z)) ≤ nativePlainMass ψ := by
      let decideRow (w : W v k) := if w ∈ A k (R k) then some b else none
      have hDec := nativeUseLayerDecoded_rowsMass_le v split tr π i q.1.1 decideRow ψ
      have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π i b := by
        unfold U nativeUseLayerDecodedPrepareAt
        exact dif_pos hk
      calc
        _ = ∑ w ∈ A k (R k), nativePlainMass (cut w) :=
          Finset.sum_coe_sort (A k (R k)) (fun w => nativePlainMass (cut w))
        _ = ∑ w : W v k, (decideRow w).elim 0
            (fun d => nativePlainMass (measuredWordSlice (w+q.1.1) *ᵥ
              (nativeUseLayerDecodedPrepare v split tr π i d *ᵥ ψ))) := by
          have hf : A k (R k) = Finset.univ.filter (fun w => w ∈ A k (R k)) := by
            ext w
            simp
          rw [hf, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro w _
          by_cases hw : w ∈ A k (R k) <;> simp [cut,hU,decideRow,hw]
        _ ≤ _ := hDec
    refine (Finset.sum_le_sum (fun z _ => ?_)).trans hLocal
    exact ih (k+1) (by omega) q.2 (cut z)

end QSampVerif.CCZInjection
