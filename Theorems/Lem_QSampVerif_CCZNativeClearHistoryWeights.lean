import Theorems.Lem_QSampVerif_CCZNativeClearTrajectory

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Classical

private def stagePrefix (s : Fin 11) : Finset (Fin 10) :=
  Finset.univ.filter fun i => i.val < s.val

private theorem stagePrefix_succ (s : Fin 10) :
    stagePrefix s.succ = insert s (stagePrefix s.castSucc) := by
  ext j
  simp only [stagePrefix, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
    Fin.val_castSucc, Finset.mem_insert]
  exact ⟨fun h => if h' : j = s then .inl h' else .inr (by
    have hn : j.val ≠ s.val := fun e => h' (Fin.ext e)
    omega), fun h => by
      rcases h with rfl | h <;> omega⟩

/-- The full chronological raw-record coefficient is the product of the
ten factored native physical coefficients. -/
theorem nativeUseClearHistoryFactor_prod (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v) (w : NativeUseClearWords v) :
    nativeUseClearHistoryFactor v split tr π b q w 10 =
      ∏ s : Fin 10, nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s) := by
  let g (s : Fin 10) := nativeUseGroupGain v split tr π b (nativeUseLayerGroup s) (q s) (w s)
  have h (s : Fin 11) : nativeUseClearHistoryFactor v split tr π b q w s = ∏ j ∈ stagePrefix s, g j := by
    induction s using Fin.induction with
    | zero =>
      change 1 = ∏ j ∈ stagePrefix 0, g j
      simp [stagePrefix]
    | succ s ih =>
      change nativeUseClearHistoryFactor v split tr π b q w s.castSucc * g s = _
      rw [ih, stagePrefix_succ, Finset.prod_insert (by simp [stagePrefix]), mul_comm]
  rw [h]
  have ht : stagePrefix 10 = .univ := by
    ext j
    simp only [stagePrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [ht]

/-- The exact allowed inner raw words at every original physical cut of
one invocation. -/
abbrev NativeUseCompatibleHistory (v : ℕ) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) :=
  ∀ s : Fin 10, ↥(nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))

/-- The retained local history has the correct conditional weight after
summing all its compatible inner words, with fixed outer Fourier masks. -/
theorem nativeUseClearHistoryFactor_weight (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : NativeUseClearHistory v)
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    (∑ y : NativeUseCompatibleHistory v π b,
      ‖nativeUseClearHistoryFactor v split tr π b q (fun s => (y s).1) 10‖ ^ 2) =
      ∏ s : Fin 10, if nativeUseGroupPasses v π (nativeUseLayerGroup s) (q s) then
        nativeUseGroupIdealWeight (nativeUseLayerGroup s) else 0 := by
  simp only [nativeUseClearHistoryFactor_prod, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (j : Fin 10) (a : ↥(nativeUseGroupAcceptSet v π b (nativeUseLayerGroup j))) =>
    ‖nativeUseGroupGain v split tr π b (nativeUseLayerGroup j) (q j) a‖ ^ 2)]
  apply Finset.prod_congr rfl
  intro j _
  exact (Finset.sum_coe_sort (nativeUseGroupAcceptSet v π b (nativeUseLayerGroup j))
    (fun a => ‖nativeUseGroupGain v split tr π b (nativeUseLayerGroup j) (q j) a‖ ^ 2)).trans
      (nativeUseGroupGain_weight v split tr π b (nativeUseLayerGroup j) (q j) (hLow j))

end QSampVerif.CCZInjection
