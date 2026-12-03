import Theorems.Lem_QSampVerif_CCZOneBadRelevantCuts
import Theorems.Lem_QSampVerif_CCZNativeFirstHighReplay
import Theorems.Lem_QSampVerif_CCZNativeLayerLocalRejection

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) × (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)

private def goodFor (v : ℕ) (i : Fin 14) (k : ℕ) (q : Q v k) : Prop :=
  ∀ hk : k < 14*10, (nativeUseLayerAddress ⟨k,hk⟩).1 = i →
    nativeUseGroupLowWeight v (nativeUseLayerGroup k) q

private def hitsFor (v : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin 14) (k : ℕ) (q : Q v k) : Prop :=
  ∃ hk : k < 14*10, (nativeUseLayerAddress ⟨k,hk⟩).1 = i ∧
    ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q

private theorem pred_cast {v : ℕ} (P : ∀ k, Q v k → Prop) {i j : ℕ} (e : i = j) (x : Q v i) :
    P j (cast (congrArg (Q v) e) x) ↔ P i x := by
  cases e
  rfl

private theorem caughtOnInvocation_of_index (v : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin 14)
    (k h : ℕ) (hK : k+h ≤ 14*10) (f : ∀ j : Fin h, Q v (k+j)) (j : Fin h)
    (hEarlier : ∀ t < j, goodFor v i (k+t) (f t))
    (hHit : hitsFor v π i (k+j) (f j)) :
    nativeUseLayerCaughtOnInvocation v π i k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) := by
  induction h generalizing k with
  | zero => exact j.elim0
  | succ h ih =>
    let e (t : Fin h) : k + (t.succ : ℕ) = (k+1) + (t : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (t : Fin h) : Q v ((k+1)+t) := cast (congrArg (Q v) (e t)) (f t.succ)
    let q := futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail
    have hk : k < 14*10 := by omega
    change nativeUseLayerCaughtOnInvocation v π i k (h+1) (f 0,q)
    unfold nativeUseLayerCaughtOnInvocation
    rw [dif_pos hk]
    revert hEarlier hHit
    refine Fin.cases ?_ (fun t => ?_) j
    · intro _ hHit
      obtain ⟨h,kEq,hTrap⟩ := hHit
      have hEq : (nativeUseLayerAddress ⟨k,hk⟩).1 = i := kEq
      rw [if_pos hEq]
      exact Or.inl hTrap
    · intro hEarlier hHit
      have hLater : nativeUseLayerCaughtOnInvocation v π i (k+1) h q := by
        apply ih (k+1) (by omega) tail t
        · intro a ha
          exact (pred_cast (goodFor v i) (e a) (f a.succ)).2
            (hEarlier a.succ (Fin.succ_lt_succ_iff.mpr ha))
        · exact (pred_cast (hitsFor v π i) (e t) (f t.succ)).2 hHit
      by_cases hHere : (nativeUseLayerAddress ⟨k,hk⟩).1 = i
      · rw [if_pos hHere]
        exact Or.inr ⟨hEarlier 0 (show (0 : Fin (h+1)) < t.succ from Nat.zero_lt_succ _) hk hHere,hLater⟩
      · rw [if_neg hHere]
        exact hLater

/-- A first relevant high injection packet induces a trapped good local
trajectory. The excluded invocation's earlier packets can all be high. -/
theorem firstOneBadHighRead_caughtInjection (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (π : Equiv.Perm (Positions v)) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (syndrome : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inl j))
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j.1).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j.1) :
    nativeUseLayerCaughtOnInvocation v π (nativeUsePacketOrder split j.1).1 0 (14*10) q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
  let f := E.symm q
  let k := nativeUseLayerPacketGroup split j.1
  let i := (nativeUsePacketOrder split j.1).1
  have hi : (nativeUseLayerAddress k).1 = i := nativeUseLayerPacketGroup_invocation split j.1
  have h := nativeUseLayer_sameInvocation_firstHigh_groups v split (nativeUseLayerTapeTable v q) j.1
    (fun t ht hUse => firstOneBadHighRead_injection_earlier v split bad _ syndrome decoder j hFirst t ht hUse)
  rw [← E.apply_symm_apply q]
  apply caughtOnInvocation_of_index v π i 0 (14*10) (by decide) f k
  · intro t ht
    apply (pred_cast (goodFor v i) (Nat.zero_add (t : ℕ)) (f t)).1
    intro _ hUse
    exact h.1 t ht (hUse.trans hi.symm)
  · apply (pred_cast (hitsFor v π i) (Nat.zero_add (k : ℕ)) (f k)).1
    exact ⟨k.isLt,hi,h.2 π hTrap⟩

/-- The actual physical branch is zero if its first relevant high
injection hits a checked trap, even for coherent arbitrary local columns
on the distinguished faulty invocation. -/
theorem nativeUseLayerPlain_oneBad_firstHighInjection_zero {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref] {I : Type*} [Fintype I]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (syndrome : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syndrome decoder = some (.inl j))
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j.1).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j.1)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10))
    (z : I → NativeUseLayerLocalAmplitudes v split tr 0) (aux : I → Ref → ℂ)
    (hGood : ∀ i, i ≠ bad → ∀ a, NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage 0 i) (z a i)) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10) q y
      (∑ a, nativeUseLayerProductState v split tr 0 (z a) (aux a)) = 0 := by
  exact nativeUseLayerPlain_caughtOnInvocation v split tr π raw b (nativeUsePacketOrder split j.1).1
    0 (14*10) (by decide) q y z aux (hGood _ j.2)
    (firstOneBadHighRead_caughtInjection v split π bad q syndrome decoder j hFirst hTrap)

end QSampVerif.CCZInjection
