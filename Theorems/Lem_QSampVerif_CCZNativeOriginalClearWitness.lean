import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeAcceptedAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeTapeGuards

private abbrev Cuts := 14*10
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

private theorem passingTape_of_clearOutcomes {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (raw : ∀ j, NativeMeasuredWord (m j))
    (accept : ∀ j, NativeMeasuredWord (m j) → Finset (NativeMeasuredWord (m j)))
    (k h : ℕ) (y : FutureUseOutcomes m raw accept k h)
    (legal : ∀ j, k ≤ j → j < k+h → ∀ a ∈ accept j (raw j), a ∈ R.accept j) :
    ∃ p : FutureUseMasks m k h, R.passes k h p := by
  induction h generalizing k with
  | zero => exact ⟨(),trivial⟩
  | succ h ih =>
    obtain ⟨a,y⟩ := y
    obtain ⟨p,hp⟩ := ih (k+1) y (fun j hLo hHi => legal j (by omega) (by omega))
    let w := R.select k (R.raw k)
    refine ⟨((a.val-w,0),p),?_,hp⟩
    have hShift : w + (a.val-w) = a.val := by abel
    change w + (a.val-w) ∈ R.accept k
    rw [hShift]
    exact legal k le_rfl (by omega) a.val a.property

/-- Any strict original clear refinement can be realized by original
consumed pads, uniformly in the choice of the still-live retained key.
The realizing pads need only reproduce the same clear acceptance. -/
theorem originalNodeTapeGuards_of_clearRefinement {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hUse : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤
      ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length)
    (hSyn : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length)
    (y : Outcomes v split tr π (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) b)
    (w : Syn v) (hw : w ∈ nativeOriginalSyndromeAccept v π)
    (z : OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) bell) :
    let E := originalNodeRetainedTapeEquiv π split tr b bell
    ∃ (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v), ∀ r i l,
      let p := E.symm (q,s,d,r,i,l)
      originalNodeTapeGuards π split tr cap F p.1 p.2.1 p.2.2 (b,bell) := by
  intro E
  let U := originalNodeFieldSuffix F 1
  let raw := nativeCCZOriginalLayerRaw v cap U
  let R := nativeCCZOriginalLayerReadPath cap U π split tr b
  let A := nativeUseLayerOriginalRawAt v split tr π raw b
  let B := nativeUseLayerOriginalAcceptAt v split tr π raw b
  have hLegal (j : ℕ) (_ : 0 ≤ j) (hj : j < 0+Cuts)
      (a : NativeMeasuredWord (nativeUseLayerGroupWidth v j)) (ha : a ∈ B j (A j)) : a ∈ R.accept j := by
    let k : Fin Cuts := ⟨j,by omega⟩
    have hRaw : A j = nativeCCZOriginalLayerSelector v cap j (U.raw j) :=
      nativeCCZOriginalLayerRaw_at cap U π split tr b k
    change a ∈ (if nativeUseLayerGroupWidth v j ≤ ((List.ofFn (U.raw j)).take cap).length then
      B j (nativeCCZOriginalLayerSelector v cap j (U.raw j)) else ∅)
    rw [if_pos (hUse k),← hRaw]
    exact ha
  obtain ⟨q,hq⟩ := passingTape_of_clearOutcomes R A B 0 Cuts y hLegal
  let S := originalNodeFieldSuffix F 143
  let H := originalDecoderLiteralReadPath cap S π bell
  obtain ⟨d,hd⟩ := passingTape_of_clearOutcomes H (fun j => H.select j (H.raw j)) (fun j _ => H.accept j) 0 11 z
    (fun _ _ _ _ ha => ha)
  let x := nativeOriginalSyndromeSelector v cap (F.raw 141)
  let s : Syn v × Syn v := (w-x,0)
  have hs : zeroSyndromeAccepted v π ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (nativeOriginalSyndromeWord v x) := by
    apply (nativeOriginalSyndromeAccept_iff π _ x).2
    rw [Equiv.apply_symm_apply]
    have he : x+s.1 = w := by change x+(w-x) = w; abel
    rwa [he]
  refine ⟨q,s,d,?_⟩
  intro r i l
  exact (originalNodeTapeGuards_retainedTape π split tr cap F (b,bell) q s d r i l).mpr ⟨hq,⟨hSyn,hs⟩,hd⟩

/-- An actual strict original Bell refinement witnesses the full clipped
width at every decoder reply. -/
theorem originalDecoderLabelOutcomes_width {v n : ℕ} (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (bell : Fin 11 → BellLabel) (z : OriginalDecoderLabelOutcomes π cap F bell) :
    ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length := by
  let R := originalDecoderLiteralReadPath cap F π bell
  obtain ⟨d,hd⟩ := passingTape_of_clearOutcomes R (fun j => R.select j (R.raw j)) (fun j _ => R.accept j) 0 11 z
    (fun _ _ _ _ h => h)
  let p := (originalDecoderPadTape v).symm d
  have hp : R.passes 0 11 (originalDecoderPadTape v p) := by
    rw [(originalDecoderPadTape v).apply_symm_apply]
    exact hd
  exact fun j => ((originalDecoderLiteralReadPath_passes cap F π bell p).1 hp j).1

end QSampVerif.TriorthogonalCCZ
