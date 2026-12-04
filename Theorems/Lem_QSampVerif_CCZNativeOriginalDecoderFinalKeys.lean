import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape
import Theorems.Lem_QSampVerif_CCZNativeTreeDecoderMass

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZGlobalPreparationLayout
open scoped Classical

/-- The final physical decoder key book uses the original retained
keys at unmeasured data positions, and the original receiver keys
updated by their own decoded Bell labels. -/
noncomputable def originalDecoderFinalKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (retained : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) : RegisterKeys v 42 :=
  (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm
    (fun j => absorbLogicalFrame π (retained.2 j) (b j).1 (b j).2,retained.1)

private noncomputable def originalDecoderPrefixKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (b : Fin 11 → BellLabel) (n : ℕ) : RegisterKeys v 42 :=
  (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm
    (fun j => if j.val < n then absorbLogicalFrame π (p j).2 (b j).1 (b j).2 else k (decoderHData j),
      fun i => k i.val)

private theorem originalDecoderPrefixKeys_step {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (b : Fin 11 → BellLabel) (j : Fin 11) :
    Function.update (originalDecoderPrefixKeys π k p b j.val) (decoderHData j)
      (absorbLogicalFrame π (p j).2 (b j).1 (b j).2) =
        originalDecoderPrefixKeys π k p b (j.val+1) := by
  let E := selectedRegister originalDecoderDataSlots (Pad (Positions v))
  let prior := originalDecoderPrefixKeys π k p b j.val
  let value := absorbLogicalFrame π (p j).2 (b j).1 (b j).2
  have hPrior (i : Fin 11) :
      prior (decoderHData i) = if i.val < j.val then absorbLogicalFrame π (p i).2 (b i).1 (b i).2 else k (decoderHData i) :=
    selectedRegister_symm_used originalDecoderDataSlots _ _ i
  have hOther (i : OriginalDecoderOutsideData) : prior i.val = k i.val :=
    selectedRegister_symm_unused originalDecoderDataSlots _ _ i
  apply E.injective
  change E (Function.update prior (decoderHData j) value) = E (E.symm _)
  rw [E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change Function.update prior (decoderHData j) value (decoderHData i) =
      if i.val < j.val+1 then absorbLogicalFrame π (p i).2 (b i).1 (b i).2 else k (decoderHData i)
    by_cases hi : i = j
    · subst i
      rw [Function.update_self,if_pos (Nat.lt_succ_self j.val)]
    · have hNe : decoderHData i ≠ decoderHData j := fun h => hi (originalDecoderDataSlots.injective h)
      rw [Function.update_of_ne hNe,hPrior]
      have h : (i.val < j.val+1) ↔ i.val < j.val := by
        have hn : i.val ≠ j.val := fun h => hi (Fin.ext h)
        omega
      exact if_congr h.symm rfl rfl
  · funext i
    change Function.update prior (decoderHData j) value i.val = k i.val
    have hNe : i.val ≠ decoderHData j := fun h => i.2 ⟨j,h.symm⟩
    rw [Function.update_of_ne hNe,hOther]

private theorem decoderFramePrefix_resolved {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel)
    (h : ∀ j, decodeBell v π (k (decoderHData j)) (p j).1 (raw j) = some (b j)) (n : Fin 12) :
    ∃ c : ℂ, decoderFramePrefix π p raw k n = some (originalDecoderPrefixKeys π k p b n.val,c) := by
  induction n using Fin.induction with
  | zero =>
    refine ⟨1,?_⟩
    change some (k,1) = some (originalDecoderPrefixKeys π k p b 0,1)
    unfold originalDecoderPrefixKeys
    simp only [Nat.not_lt_zero,if_false]
    exact congrArg (fun k' : RegisterKeys v 42 => some (k',1))
      ((selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm_apply_apply k).symm
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c * authenticatedHadamardCoeff v π (k (decoderHData j)) (p j).1 (p j).2 (raw j) (b j),?_⟩
    let prior := originalDecoderPrefixKeys π k p b j.val
    have hPrior : prior (decoderHData j) = k (decoderHData j) :=
      (selectedRegister_symm_used originalDecoderDataSlots _ _ j).trans (if_neg (Nat.lt_irrefl j.val))
    change ((decoderFramePrefix π p raw k j.castSucc).bind (decoderFrameStep π p raw j)) = _
    rw [hc,Option.bind_some]
    change decoderFrameStep π p raw j (prior,c) = _
    unfold decoderFrameStep
    dsimp only
    rw [hPrior,h j]
    change some (Function.update prior (decoderHData j) (absorbLogicalFrame π (p j).2 (b j).1 (b j).2),_) = _
    unfold prior
    rw [originalDecoderPrefixKeys_step]
    rfl

/-- With the original decoded Bell labels fixed, averaging the
consumed data and fresh-first pads leaves the same final key table. -/
theorem decoderFramePrefix_originalDecoderFinalKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel)
    (h : decodeBellPairs v 11 π (fun j => k (decoderHData j)) (fun j => (p j).1) raw = some b) :
    ∃ c : ℂ, decoderFramePrefix π p raw k 11 =
      some (originalDecoderFinalKeys π (fun i => k i.val,fun j => (p j).2) b,c) := by
  have hLocal := (decodeBellPairs_eq_some v 11 π _ _ raw b).1 h
  obtain ⟨c,hc⟩ := decoderFramePrefix_resolved π k p raw b hLocal 11
  refine ⟨c,?_⟩
  rw [hc]
  congr 2
  unfold originalDecoderPrefixKeys originalDecoderFinalKeys
  congr 2
  funext j
  exact if_pos j.isLt

end QSampVerif.TriorthogonalCCZ
