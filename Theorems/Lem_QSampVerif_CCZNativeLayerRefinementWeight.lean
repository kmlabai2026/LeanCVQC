import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryMass

set_option autoImplicit false
set_option maxRecDepth 4000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private def groupBellPairs : NativeUseGroup → ℕ
  | .hadamard _ => 1
  | .controlled _ => 8
  | .direct _ => 0

private theorem nativeUseGroupIdealWeight_eq_base (g : NativeUseGroup) :
    nativeUseGroupIdealWeight g = (1/4 : ℝ)^(groupBellPairs g) := by
  cases g with
  | hadamard h => simp [nativeUseGroupIdealWeight, groupBellPairs]
  | direct d => rfl
  | controlled c =>
    have hScale : plusTrapScale (Fin 2) = (2 : ℂ)⁻¹ := by
      unfold plusTrapScale
      rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [nativeUseGroupIdealWeight, hScale, norm_pow, norm_inv, Complex.norm_ofNat]
    norm_num [groupBellPairs]

/-- One original invocation executes the 28 Bell pairs and three
direct reads accounted for by its complete decoded record. -/
theorem nativeUseLocalIdealWeight_eq :
    (∏ s : Fin 10, nativeUseGroupIdealWeight (nativeUseLayerGroup s)) * (1/8 : ℝ) =
      (Fintype.card UseDecodedRecord : ℝ)⁻¹ := by
  have hCount : (∑ s : Fin 10, groupBellPairs (nativeUseLayerGroup s)) = 28 := by decide
  simp only [nativeUseGroupIdealWeight_eq_base,Finset.prod_pow_eq_pow_sum,hCount,card_useDecodedRecord]
  norm_num

private noncomputable def layerBellCount (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => groupBellPairs (nativeUseLayerGroup k) + layerBellCount (k+1) h

private theorem layerBellCount_full : layerBellCount 0 (14*10) = 28*14 := by decide

/-- The underlying plaintext check on the complete recovered grouped tape.
It includes the strict syndrome test and the trap support test. -/
def nativeUseLayerTapePasses (v : ℕ) (π : Equiv.Perm (Positions v)) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q =>
      (∃ hk : k < 14*10,
        let i : Fin (14*10) := ⟨k,hk⟩
        let E := nativeUseLayerWordEquiv v i
        nativeUseGroupPasses v π (nativeUseLayerGroup (nativeUseLayerAddress i).2) ((E.prodCongr E) q.1)) ∧
      nativeUseLayerTapePasses v π (k+1) h q.2

private theorem nativeUseLayerIdealTapeWeight_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h) :
    nativeUseLayerIdealTapeWeight v π k h q =
      if nativeUseLayerTapePasses v π k h q then (1/4 : ℝ)^(layerBellCount k h) else 0 := by
  induction h generalizing k with
  | zero => simp [nativeUseLayerIdealTapeWeight, nativeUseLayerTapePasses, layerBellCount]
  | succ h ih =>
    by_cases hk : k < 14*10
    · let i : Fin (14*10) := ⟨k,hk⟩
      let E := nativeUseLayerWordEquiv v i
      let g := nativeUseLayerGroup (nativeUseLayerAddress i).2
      let pass := nativeUseGroupPasses v π g ((E.prodCongr E) q.1)
      have he : (∃ hk : k < 14*10,
          let j : Fin (14*10) := ⟨k,hk⟩
          let F := nativeUseLayerWordEquiv v j
          nativeUseGroupPasses v π (nativeUseLayerGroup (nativeUseLayerAddress j).2) ((F.prodCongr F) q.1)) ↔ pass :=
        ⟨fun h => h.choose_spec, fun h => ⟨hk,h⟩⟩
      rw [nativeUseLayerIdealTapeWeight, dif_pos hk, ih, nativeUseLayerTapePasses, he]
      change ((if pass then nativeUseGroupIdealWeight g else 0) *
        if nativeUseLayerTapePasses v π (k+1) h q.2 then (1/4 : ℝ)^layerBellCount (k+1) h else 0) = _
      have hg : nativeUseLayerGroup k = g := nativeUseLayerGroup_eq_local i
      rw [nativeUseGroupIdealWeight_eq_base, layerBellCount, hg, pow_add]
      by_cases hPass : pass <;> by_cases hTail : nativeUseLayerTapePasses v π (k+1) h q.2 <;>
        simp [hPass,hTail]
    · simp [nativeUseLayerIdealTapeWeight, nativeUseLayerTapePasses, hk]

/-- The exact ideal low-weight scalar is either zero or the reciprocal of
the number of complete decoded refinements. This includes the intrinsic
probability of the three direct measurement outcomes at every invocation. -/
theorem nativeUseLayerIdealRefinementWeight_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 =
      if nativeUseLayerTapePasses v π 0 (14*10) q
      then (Fintype.card (Fin 14 → UseDecodedRecord) : ℝ)⁻¹ else 0 := by
  rw [nativeUseLayerIdealTapeWeight_eq, layerBellCount_full, Fintype.card_fun,
    Fintype.card_fin, card_useDecodedRecord]
  split
  · have h4 : (1/4 : ℝ) = ((2:ℝ)^2)⁻¹ := by norm_num
    have h8 : (1/8 : ℝ) = ((2:ℝ)^3)⁻¹ := by norm_num
    rw [h4, h8, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_inv_rev, ← pow_add]
    simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  · exact zero_mul _

/-- Summing all complete decoded records for one low-weight outer history
gives at most one complete ideal copy. The same bound holds even if
earlier checks have selected this Fourier history and permutation. -/
theorem nativeUseLayerIdealRefinementWeight_total_le (v : ℕ) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    (∑ _ : Fin 14 → UseDecodedRecord, nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14) ≤ 1 := by
  simp only [nativeUseLayerIdealRefinementWeight_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCard : (Fintype.card (Fin 14 → UseDecodedRecord) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, card_useDecodedRecord]
    positivity
  split
  · exact le_of_eq (mul_inv_cancel₀ hCard)
  · simp

end QSampVerif.CCZInjection
