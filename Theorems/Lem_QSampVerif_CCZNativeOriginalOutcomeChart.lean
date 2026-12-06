import Theorems.Lem_QSampVerif_CCZNativeLocalWordTable
import Theorems.Lem_QSampVerif_NativeTerminalReadChart

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation NativeFixedTranscript
open scoped Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem outcomeAt_index_cast (v : ℕ) (raw : ∀ k, W v k)
    (accept : ∀ k, W v k → Finset (W v k)) (k h : ℕ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) raw accept k h)
    {a b : ℕ} (e : a = b) (ha : k ≤ a) (hb : a < k+h) :
    (Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) e))
      (futureUseOutcomeAt v raw accept k h y a ha hb) =
        futureUseOutcomeAt v raw accept k h y b (e ▸ ha) (e ▸ hb) := by
  cases e
  rfl

/-- The chronological accepted-row equivalence reads exactly the same
local original report as the physical CCZ outcome projection. -/
theorem nativeUseOutcomeAt_terminalReadOutcomesEquiv (v : ℕ) (raw : ∀ k, W v k)
    (accept : ∀ k, W v k → Finset (W v k)) (k h : ℕ)
    (y : ∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) (i : Fin h) :
    futureUseOutcomeAt v raw accept k h (terminalReadOutcomesEquiv raw accept k h y)
      (k+i) (by omega) (by omega) = y i := by
  induction h generalizing k with
  | zero => exact i.elim0
  | succ h ih =>
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [terminalReadOutcomesEquiv,futureUseOutcomeAt,
        dif_pos (show k = k+((0 : Fin (h+1)) : ℕ) by simp)]
      rfl
    · let C (j : ℕ) := ↥(accept j (raw j))
      let e (s : Fin h) : k+(s.succ : ℕ) = k+1+(s : ℕ) := by simp only [Fin.val_succ]; omega
      let tail (s : Fin h) : C (k+1+s) := Equiv.cast (congrArg C (e s)) (y s.succ)
      have hNot : k ≠ k+(s.succ : ℕ) := by simp only [Fin.val_succ]; omega
      simp only [terminalReadOutcomesEquiv,futureUseOutcomeAt,dif_neg hNot]
      change futureUseOutcomeAt v raw accept (k+1) h (terminalReadOutcomesEquiv raw accept (k+1) h tail)
        (k+(s.succ : ℕ)) _ _ = y s.succ
      apply (Equiv.cast (congrArg C (e s))).injective
      exact (outcomeAt_index_cast v raw accept (k+1) h _ (e s) _ _).trans (ih (k+1) tail s)

/-- The fourteen original invocation outcome tables retain every
accepted hidden word from the complete original physical history. -/
theorem nativeUseLocalOutcomeTables_injective (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :
    Function.Injective (fun y i s => nativeUseLocalOutcomeTable v split tr π raw b i y s) := by
  intro y z h
  let raw' := nativeUseLayerOriginalRawAt v split tr π raw b
  let test := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let E := terminalReadOutcomesEquiv raw' test 0 (14*10)
  apply E.symm.injective
  funext j
  let i := (nativeUseLayerAddress j).1
  let s := (nativeUseLayerAddress j).2
  have hj : nativeUseLocalCut i s = j := finProdFinEquiv.apply_symm_apply j
  let A (i : ℕ) := ↥(test i (raw' i))
  let cast := Equiv.cast (congrArg A (Nat.zero_add j.val))
  apply cast.injective
  have hObs := nativeUseLocalOutcomeTable_word_injective v split tr π raw b i s y z (congrFun (congrFun h i) s)
  dsimp only at hObs
  have hY := nativeUseOutcomeAt_terminalReadOutcomesEquiv v raw' test 0 (14*10) (E.symm y) j
  have hZ := nativeUseOutcomeAt_terminalReadOutcomesEquiv v raw' test 0 (14*10) (E.symm z) j
  change futureUseOutcomeAt v raw' test 0 (14*10) (E (E.symm y)) (0+j.val) _ _ = E.symm y j at hY
  change futureUseOutcomeAt v raw' test 0 (14*10) (E (E.symm z)) (0+j.val) _ _ = E.symm z j at hZ
  rw [E.apply_symm_apply] at hY hZ
  rw [← hY,← hZ]
  let episodeZero := Nat.zero_add j.val
  have hn : j.val < 14*10 := j.isLt
  have hy := outcomeAt_index_cast v raw' test 0 (14*10) y episodeZero (by omega) (by omega)
  have hz := outcomeAt_index_cast v raw' test 0 (14*10) z episodeZero (by omega) (by omega)
  change cast _ = cast _
  rw [hy,hz]
  let j₀ := nativeUseLocalCut i s
  let e := congrArg Fin.val hj
  have hObs' := congrArg (Equiv.cast (congrArg A e)) hObs
  change (Equiv.cast (congrArg A e)) (futureUseOutcomeAt v raw' test 0 (14*10) y j₀ _ _) =
    (Equiv.cast (congrArg A e)) (futureUseOutcomeAt v raw' test 0 (14*10) z j₀ _ _) at hObs'
  have hOne (x : FutureUseOutcomes (nativeUseLayerGroupWidth v) raw' test 0 (14*10)) :=
    outcomeAt_index_cast v raw' test 0 (14*10) x e (Nat.zero_le _) j₀.isLt
  exact (hOne y).symm.trans (hObs'.trans (hOne z))

end QSampVerif.CCZInjection
