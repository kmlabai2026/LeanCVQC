import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_RSPVerifierChoices

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private def residueStep {m : ℕ} (hm : 0 < m) (state : Fin m) (bit : Bool) : Fin m :=
  ⟨(2 * state.val + bit.toNat) % m, Nat.mod_lt _ hm⟩

private theorem accumulateResidue {m : ℕ} (hm : 0 < m) (start : Fin m) (k : ℕ) (coin : Qubits k) :
    ((List.ofFn coin).foldl (residueStep hm) start).val = (start.val * 2^k + bitsToNat coin) % m := by
  induction k generalizing start with
  | zero => simp [bitsToNat, Nat.mod_eq_of_lt start.isLt]
  | succ k ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih, bitsToNat_cons, pow_succ]
    change ((((2 * start.val + (coin 0).toNat) % m) * 2^k) + bitsToNat (Fin.tail coin)) % m = _
    let leader := 2 * start.val + (coin 0).toNat
    let tail := bitsToNat (Fin.tail coin)
    have hReset : ((leader % m) * 2^k + tail) % m = (leader * 2^k + tail) % m := by
      rw [Nat.add_mod ((leader % m) * 2^k), Nat.add_mod (leader * 2^k),
        Nat.mul_mod (leader % m), Nat.mod_mod, ← Nat.mul_mod leader]
    rw [hReset]
    congr 1
    dsimp only [leader, tail]
    ring

private theorem finiteResidueReadout_polytime {m : ℕ} (hm : 0 < m) (code : Fin m → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (k : ℕ) (coin : Qubits k),
      letI : NeZero m := ⟨hm.ne'⟩
      f (List.ofFn coin) = code (residueTicket (bitsEquivFin k coin)) := by
  let start : Fin m := ⟨0, hm⟩
  refine ⟨fun raw => code (raw.foldl (residueStep hm) start),
    FiniteStateReadout.polytime (residueStep hm) code start, ?_⟩
  intro k coin
  apply congrArg code
  apply Fin.ext
  rw [accumulateResidue hm start]
  simp [start, residueTicket, bitsEquivFin_apply]

/-- Original test questions are emitted from the fair-coin field by a fixed
residue scan and the exact test decoder. -/
theorem rspTestQuestionCodes_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (k : ℕ) (coin : Qubits k),
      let trial := sourceTrial (sampleSourceCoins k coin)
      f (List.ofFn coin) = tup [trial.first.fixedCode (Question.frameWidth 9), trial.second.code] := by
  let code (j : Fin sourceCoinCount) : Str :=
    let t := sourceTrial (sourceCoinEquiv.symm j)
    tup [t.first.fixedCode (Question.frameWidth 9), t.second.code]
  obtain ⟨f, hf, hSpec⟩ := finiteResidueReadout_polytime sourceCoinCount_pos code
  exact ⟨f, hf, fun k coin => hSpec k coin⟩

/-- Original preparation questions are emitted with the exact tag-axis
sampler, for each of the two computation modes and four equatorial choices. -/
theorem rspPreparationQuestionCode_polytime (mode : RSPComputationMode) (choice : Fin 4) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (bits : ℕ) (coin : Qubits (tagSampleBits bits)),
      let q := preparationQuestion 9 (rspPreparationAxes mode choice (sampleRSPTagAxes bits coin))
      f (List.ofFn coin) = q.fixedCode (Question.frameWidth 9) := by
  let code (j : Fin (5^8)) : Str :=
    let q := preparationQuestion 9 (rspPreparationAxes mode choice (finFunctionFinEquiv.symm j))
    q.fixedCode (Question.frameWidth 9)
  obtain ⟨f, hf, hSpec⟩ := finiteResidueReadout_polytime (m := 5^8) (by decide) code
  exact ⟨f, hf, fun bits coin => hSpec (tagSampleBits bits) coin⟩

end QSampVerif.HNTest
