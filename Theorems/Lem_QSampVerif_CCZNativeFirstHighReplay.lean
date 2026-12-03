import Theorems.Lem_QSampVerif_CCZNativeFirstHighAddress

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) × (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)

private def hitsTrap (v : ℕ) (π : Equiv.Perm (Positions v)) (k : ℕ) (q : Q v k) : Prop :=
  k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q

private theorem pred_cast {v : ℕ} (P : ∀ k, Q v k → Prop) {i j : ℕ} (e : i = j) (x : Q v i) :
    P j (cast (congrArg (Q v) e) x) ↔ P i x := by
  cases e
  rfl

private theorem caughtAfterGood_of_index (v : ℕ) (π : Equiv.Perm (Positions v)) (k h : ℕ)
    (f : ∀ j : Fin h, Q v (k+j)) (j : Fin h)
    (hEarlier : ∀ t < j, nativeUseLayerGoodCut v (k+t) (f t))
    (hHit : hitsTrap v π (k+j) (f j)) :
    nativeUseLayerCaughtAfterGood v π k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) := by
  induction h generalizing k with
  | zero => exact j.elim0
  | succ h ih =>
    let e (i : Fin h) : k + (i.succ : ℕ) = (k+1) + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : Q v ((k+1)+i) := cast (congrArg (Q v) (e i)) (f i.succ)
    change hitsTrap v π k (f 0) ∨ (nativeUseLayerGoodCut v k (f 0) ∧
      nativeUseLayerCaughtAfterGood v π (k+1) h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail))
    revert hEarlier hHit
    refine Fin.cases ?_ (fun i => ?_) j
    · intro _ hHit
      exact Or.inl hHit
    · intro hEarlier hHit
      refine Or.inr ⟨hEarlier 0 (show (0 : Fin (h+1)) < i.succ from Nat.zero_lt_succ _), ?_⟩
      apply ih (k+1) tail i
      · intro t ht
        exact (pred_cast (nativeUseLayerGoodCut v) (e t) (f t.succ)).2
          (hEarlier t.succ (Fin.succ_lt_succ_iff.mpr ht))
      · exact (pred_cast (hitsTrap v π) (e i) (f i.succ)).2 hHit

/-- An earliest high-weight original physical packet that hits the checked
trap makes the chronological branch zero. The proof uses the literal
original record order and keeps the later physical residual unrestricted. -/
theorem nativeUseLayerCaughtAfterGood_of_firstHigh (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (j : Fin (14*59)) (hFirst : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = some j)
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j) :
    nativeUseLayerCaughtAfterGood v π 0 (14*10) q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
  let f := E.symm q
  let k := nativeUseLayerPacketGroup split j
  have h := nativeUseLayer_firstHigh_groups v split (nativeUseLayerTapeTable v q) j hFirst
  rw [← E.apply_symm_apply q]
  apply caughtAfterGood_of_index v π 0 (14*10) f k
  · intro t ht
    apply (pred_cast (nativeUseLayerGoodCut v) (Nat.zero_add (t : ℕ)) (f t)).1
    exact ⟨t.isLt,h.1 t ht⟩
  · apply (pred_cast (hitsTrap v π) (Nat.zero_add (k : ℕ)) (f k)).1
    exact ⟨k.isLt,h.2 π hTrap⟩

set_option maxHeartbeats 700000 in
/-- For any fixed compatible inner record and any future raw transcript,
a trajectory charged to its first high-weight original packet vanishes
whenever that packet's permuted support intersects a checked trap. -/
theorem nativeUseLayerPlain_firstHigh_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (j : Fin (14*59)) (hFirst : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = some j)
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tr π raw b) (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10) q y (nativeUseClearLayerEncode v split tr b 0 φ) = 0 :=
  nativeUseLayerPlain_trap_zero v split tr π raw b 0 (14*10) φ q
    (nativeUseLayerCaughtAfterGood_of_firstHigh v split π q j hFirst hTrap) y

end QSampVerif.CCZInjection
