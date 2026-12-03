import Theorems.Lem_QSampVerif_HNNativeResponsePlacement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped Matrix

/-- The moved first response has the same ordered raw report as the original,
with no change to either of the private QFHE coin registers. -/
def placeFirstRecord {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (B : RoundStep k) :
    CompiledCHSHRecord S κ L ℓ B.outW.length ≃
      CompiledCHSHRecord S κ L ℓ (placeSourceRound e B).outW.length where
  toFun r := (r.1, r.2.1, fun j => r.2.2 (Fin.cast (placeSourceRound_report_length e B) j))
  invFun r := (r.1, r.2.1, fun j => r.2.2 (Fin.cast (placeSourceRound_report_length e B).symm j))
  left_inv r := by
    rcases r with ⟨g, u, a⟩
    simp
  right_inv r := by
    rcases r with ⟨g, u, a⟩
    simp

private theorem ofFn_reindexed {p q : ℕ} (h : p = q) (x : Qubits q) :
    (List.ofFn fun j => x (Fin.cast h j)) = List.ofFn x := by
  subst q
  rfl

theorem decodedLabel_placeFirstRecord {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (B : RoundStep k) (r : CompiledCHSHRecord S κ L ℓ B.outW.length) (msg : Str) (decode : RSPFirstDecoder) :
    decodedLabel S κ L ℓ (placeFirstRecord e S κ L ℓ B r) msg decode = decodedLabel S κ L ℓ r msg decode := by
  unfold decodedLabel compiledCHSHFirstLabel
  simp only [placeFirstRecord, Equiv.coe_fn_mk, ofFn_reindexed]

theorem compiledFirstOperator_place {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (B : RoundStep k) (r : CompiledCHSHRecord S κ L ℓ B.outW.length) (msg : Str) :
    compiledFirstOperator S κ L ℓ (placeSourceRound e B) msg (placeFirstRecord e S κ L ℓ B r) =
      embedOp (compiledFirstOperator S κ L ℓ B msg r) e := by
  let h := placeSourceRound_report_length e B
  have hGet (j : Fin (placeSourceRound e B).outW.length) :
      (placeSourceRound e B).outW.get j = e (B.outW.get (Fin.cast h j)) := by
    let j' : Fin (B.outW.map (fun i => e i)).length := ⟨j.val, j.isLt⟩
    calc
      _ = (B.outW.map (fun i => e i))[j'.val] := List.get_eq_getElem (i := j')
      _ = e (B.outW.get (Fin.cast h j)) := List.getElem_map (fun i => e i)
  simp only [compiledFirstOperator, placeFirstRecord, Equiv.coe_fn_mk, placeSourceRound_responseMatrix,
    embedOp_smul, embedOp_mul, embedOp_diagonal]
  congr 3
  funext x
  have he : (∀ j : Fin (placeSourceRound e B).outW.length,
      x ((placeSourceRound e B).outW.get j) = r.2.2 (Fin.cast h j)) ↔
        ∀ j : Fin B.outW.length, (x ∘ e) (B.outW.get j) = r.2.2 j := by
    constructor
    · intro hr j
      simpa only [hGet, Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply] using hr (Fin.cast h.symm j)
    · intro hr j
      simpa only [hGet, Function.comp_apply] using hr (Fin.cast h j)
  simp only [he]

private theorem trialEffect_place {k d : ℕ} (e : Fin k ↪ Fin d) (T : Trial 9) (S : QFHEScheme) (κ L ℓ : ℕ)
    (first B : RoundStep k) (decode : RSPFirstDecoder) :
    trialEffect T S κ L ℓ (placeSourceRound e first) (placeSourceRound e B) decode =
      embedOp (trialEffect T S κ L ℓ first B decode) e := by
  let q := T.first.fixedCode ℓ
  let f := placeFirstRecord e S κ L q.length first
  unfold trialEffect
  rw [embedOp_sum]
  symm
  refine Fintype.sum_equiv f _ _ (fun r => ?_)
  dsimp only [f, q]
  simp only [compiledFirstOperator_place, decodedLabel_placeFirstRecord, placeSourceRound_responseEffect,
    embedOp_mul, embedOp_adjoint]

/-- The exact sampled physical score does not depend on untouched spectator
coordinates, including the other copies in a repeated prefix experiment. -/
theorem sampledSourceWinEffect_place {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep k) (decode : RSPFirstDecoder) :
    sampledSourceWinEffect S κ L bits (placeSourceRound e first) (placeSourceRound e B) decode =
      embedOp (sampledSourceWinEffect S κ L bits first B decode) e := by
  simp only [sampledSourceWinEffect, embedOp_smul, embedOp_sum, trialEffect_place]

theorem nativePrefix_circuitEffect_win {k d : ℕ} (reps : ℕ) (payload : Fin k ↪ Fin d) (event : Fin d)
    (hSep : ∀ j, payload j ≠ event) (program : Layered d) (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep k) (decode : RSPFirstDecoder) :
    let ℒ := onBanks reps payload event hSep
    let w := fallbackWire ℒ
    circuitEffect reps payload event hSep program (sampledSourceWinEffect S κ L bits first B decode) =
      sampledCliffordScore S κ L bits (placeSourceRound w first) (placeSourceRound w B)
        (runLayered (circuit ℒ program) (zeroState (width reps k d))) decode := by
  dsimp only
  rw [← sampledSourceWinEffect_value, sampledSourceWinEffect_place, sourceEffectValue_quadratic]
  rfl

end QSampVerif.HNTest.NativeLabel
