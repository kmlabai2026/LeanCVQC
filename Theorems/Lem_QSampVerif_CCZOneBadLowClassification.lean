import Theorems.Lem_QSampVerif_CCZOneBadGoodFactors

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Classical

private abbrev T := 14*10
private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) ×
  (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)

/-- The source's absent first-relevant-high branch is exactly the
simultaneous low-weight condition over its 789 actual locations. -/
theorem firstOneBadHighRead_none_iff (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad : Fin 14) (q : ∀ k : Fin T, Q v k) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) :
    firstOneBadHighRead v split bad q syn decoder = none ↔
      ∀ j : OneBadRelevantRead split bad, (oneBadReadSupport v split bad q syn decoder j).card < 3^v := by
  unfold firstOneBadHighRead
  dsimp only
  split
  next hn =>
    have ⟨j,hj⟩ := hn
    have hHigh := (Finset.mem_filter.mp hj).2
    constructor
    · intro h
      cases h
    · intro h
      exact (Nat.not_lt_of_ge hHigh (h j)).elim
  next hn =>
    refine ⟨fun _ j => Nat.lt_of_not_ge (fun hj => hn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩),fun _ => rfl⟩

/-- All decoder endpoints see low effective weight on a history with
no relevant high location. -/
theorem firstOneBadHighRead_none_effectiveDecoderLowWeight (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad : Fin 14) (q : ∀ k : Fin T, Q v k) (syn : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (h : firstOneBadHighRead v split bad q syn decoder = none) : effectiveDecoderLowWeight v bad syn decoder := by
  have hLow := (firstOneBadHighRead_none_iff v split bad q syn decoder).1 h
  intro j
  constructor
  · exact hLow (.inr (j,0))
  · have hz := hLow (.inr (j,1))
    simpa only [oneBadReadSupport,if_neg (by decide : (1 : Fin 2) ≠ 0)] using hz

private theorem good_cut_cast (v : ℕ) (i : Fin 14) {k k' : ℕ} (e : k = k') (q : Q v k)
    (h : ∀ hk : k < T, (nativeUseLayerAddress ⟨k,hk⟩).1 = i → nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) :
    ∀ hk : k' < T, (nativeUseLayerAddress ⟨k',hk⟩).1 = i →
      nativeUseGroupLowWeight v (nativeUseLayerGroup k') (cast (congrArg (Q v) e) q) := by
  cases e
  exact h

/-- The thirteen unflagged injection trajectories are low weight on
every history with no relevant high location. -/
theorem firstOneBadHighRead_none_locallyLow (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad i : Fin 14) (hi : i ≠ bad) (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 T)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (h : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn decoder = none) :
    nativeUseLayerLocallyLow v i 0 T q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 T
  have hTable := nativeUseLayerLocallyLow_equiv v i 0 T (E.symm q)
  rw [E.apply_symm_apply] at hTable
  have hLow := (firstOneBadHighRead_none_iff v split bad (nativeUseLayerTapeTable v q) syn decoder).mp h
  apply hTable.2
  intro t
  change ∀ hk : 0 + t.val < T, (nativeUseLayerAddress ⟨0+t.val,hk⟩).1 = i →
    nativeUseGroupLowWeight v (nativeUseLayerGroup (0+t.val)) (E.symm q t)
  let C := Equiv.cast (congrArg (Q v) (Nat.zero_add (t : ℕ)))
  have hq : E.symm q t = C.symm (nativeUseLayerTapeTable v q t) :=
    (C.symm_apply_apply (E.symm q t)).symm
  rw [hq]
  apply good_cut_cast v i (Nat.zero_add (t : ℕ)).symm (nativeUseLayerTapeTable v q t)
  intro ht hI
  exact nativeUseLayerGroup_low_of_invocationPackets v split (nativeUseLayerTapeTable v q) i t hI
    (fun k hk => hLow (.inl ⟨k,hk ▸ hi⟩))

end QSampVerif.CCZInjection
