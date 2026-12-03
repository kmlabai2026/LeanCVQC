import Theorems.Lem_QSampVerif_CCZNativePlacedTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryFactor

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical
universe u

private abbrev Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem avoidsTrap_cast (v : ℕ) (π : Equiv.Perm (Positions v)) {g g' : NativeUseGroup}
    (e : g = g') (q : Word v g × Word v g) :
    nativeUseGroupAvoidsTrap v π g'
      (((Equiv.cast (congrArg (Word v) e)).prodCongr (Equiv.cast (congrArg (Word v) e))) q) ↔
      nativeUseGroupAvoidsTrap v π g q := by
  cases e
  rfl

/-- The addressed entangled physical slice vanishes when the recovered
outer history hits any checked trap in that original cut. -/
theorem nativeUseLayerEntangledStep_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (q : W v k × W v k) (w : W v k) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (hW : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
      (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q) :
    measuredWordSlice (w+q.1) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseClearLayerEncode v split tr b k φ) = 0 := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let x := E w
  let z := (E.prodCongr E) q
  let f := nativeUseClearLayerInputFocus v split tr b k φ
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerOutputEquiv v split tr Ref k
  have hLocal := nativeUseClearStep_trap_zero v split tr π (b i) s f z x
    ((nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hW)
    (mt (avoidsTrap_cast v π (nativeUseLayerGroup_eq_local k) q).1 hTrap)
  funext out
  rw [nativeUseLayerDecodedPrepare_slice_apply, nativeUseClearLayerEncode_inputEquiv v split tr b k φ,
    nativeUseLayerWordEquiv_shift]
  have hIn : ((nativeUseClearBoundary v split tr (b i) s.castSucc f) ∘ D) ∘ D.symm =
      nativeUseClearBoundary v split tr (b i) s.castSucc f := by
    funext a
    simp [Function.comp_def, D]
  change (measuredWordSlice (x+z.1) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ
        (((nativeUseClearBoundary v split tr (b i) s.castSucc f) ∘ D) ∘ D.symm))) (C out) = 0
  rw [hIn, hLocal]
  rfl

/-- A tape is caught if it hits a checked trap before encountering any cut
whose input can have a high-weight predecessor. This records which
histories can be proved zero on the canonical entangled input. -/
def nativeUseLayerCaughtAfterGood (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => False
  | k, h+1, q =>
    (k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1) ∨
    (nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerCaughtAfterGood v π (k+1) h q.2)

private theorem loadedSuffixPlain_scaled (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix ((Fin (m k) → ZMod 2) × V (k+1)) (V k) ℂ)
    (raw : ∀ k, Fin (m k) → ZMod 2)
    (accept : ∀ k, (Fin (m k) → ZMod 2) → Finset (Fin (m k) → ZMod 2))
    (k h : ℕ) (q : FutureUseMasks m k h) (y : FutureUseOutcomes m raw accept k h)
    (a : ℂ) (ψ : V k → ℂ) :
    loadedSuffixPlain m V U raw accept k h q y (a • ψ) =
      a • loadedSuffixPlain m V U raw accept k h q y ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    change loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2
      (measuredWordSlice ((y.1 : Fin (m k) → ZMod 2) + q.1.1) *ᵥ (U k *ᵥ (a • ψ))) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ih]
    rfl

set_option maxHeartbeats 700000 in
/-- Starting from the actual canonical layer, every compatible under-pad
trajectory is zero as soon as a trap is hit prior to or at the first
potentially high-weight cut. Any later adversarial residual also gives zero. -/
theorem nativeUseLayerPlain_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (hCaught : nativeUseLayerCaughtAfterGood v π k h q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tr π raw b) (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseClearLayerEncode v split tr b k φ) = 0 := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => exact False.elim hCaught
  | succ h ih =>
    change (k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1) ∨
      (nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerCaughtAfterGood v π (k+1) h q.2) at hCaught
    have hk : k < 14*10 := hCaught.elim And.left (fun h => h.1.1)
    let i : Fin (14*10) := ⟨k,hk⟩
    let row := (y.1 : W v k)
    have hRow : row ∈ A k (R k) := y.1.2
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π i b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos hk
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice (row+q.1.1) *ᵥ (U k *ᵥ nativeUseClearLayerEncode v split tr b k φ)) = 0
    rw [hU]
    rcases hCaught with ⟨_,hTrap⟩ | ⟨⟨_,hLow⟩,hTail⟩
    · have hHit := nativeUseLayerEntangledStep_trap_zero v split tr π raw b i q.1 row φ hRow hTrap
      rw [hHit, ← zero_smul ℂ (0 : V (k+1) → ℂ), loadedSuffixPlain_scaled, zero_smul]
    · have hStep := nativeUseLayerEntangledStep v split tr π raw b i q.1 row φ hRow hLow
      rw [hStep, loadedSuffixPlain_scaled, ih (k+1) _ q.2 hTail y.2, smul_zero]

end QSampVerif.CCZInjection
