import Theorems.Lem_QSampVerif_RSPCompactMBQCPlacement
import Theorems.Lem_QSampVerif_RSPFreshScratch
import Theorems.Lem_QSampVerif_RSPHonestMBQCInputState

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

/-- The physical scratch starts at the end of the complete routed source
core, immediately after all its spectator coordinates. -/
theorem mbqcSplitPlacement_appendScratch (m k base : ℕ) (hd : base + k ≤ m) :
    appendScratchPlacement (wireOffset base hd) (k * 7) =
      mbqcSplitPlacement (n := m + k * 7) k base m hd (Nat.le_refl _) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  induction i using Fin.addCases with
  | left j =>
    simp only [appendScratchPlacement_data, mbqcSplitPlacement_val, Fin.val_castAdd, if_pos j.isLt]
    rfl
  | right j =>
    have hRight : ¬(Fin.natAdd k j).val < k := by change ¬k + j.val < k; omega
    rw [appendScratchPlacement_scratch, mbqcSplitPlacement_val, if_neg hRight]
    change m + j.val = m + (k + j.val - k)
    omega

private theorem referenceMarginal_appendZero_rankOne {m k : ℕ}
    (e : Fin k ↪ Fin m) (q : ℕ) (ψ : QState m) (base : QState k) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    let full := appendZeroState ψ q
    let expected := appendZeroState base q
    referenceMarginal (appendScratchPlacement e q) (Matrix.vecMulVec full (star full)) =
      (weight : ℂ) • Matrix.vecMulVec expected (star expected) := by
  dsimp only
  rw [referenceMarginal_appendZero, hMarginal]
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, appendZeroState, star_mul]
  ring

/-- An arbitrary physical branch after the original source prefix feeds
the compact adaptive effect through its ordered data and scratch marginal. -/
theorem runFrom_placedMBQC_marginal_after_prefix {n : ℕ} (base work : ℕ) (copies : List MBQCDimensions)
    (hd : base + mbqcVertexCount copies ≤ work) (hw : work + mbqcVertexCount copies * 7 ≤ n)
    (front : List (RoundStep n)) (next : Transcript → Str) (accept : Transcript → Bool)
    (k : ℕ) (tr : Transcript) (ψ : QState n) :
    let total := mbqcVertexCount copies
    let E := mbqcSplitPlacement total base work hd hw
    let tail := placedMBQCSteps (n := n) base work copies hd hw
    runFrom (party next accept) ⟨n, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length k tr ψ =
      ((adaptiveEffect (compactMBQCProver copies) next accept 0 k tr) *
        referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let P := compactMBQCProver copies
  let E := mbqcSplitPlacement (mbqcVertexCount copies) base work hd hw
  let tail := placedMBQCSteps (n := n) base work copies hd hw
  have h := runFrom_after_prefix (remapProver P E) front next accept 0 k tr ψ
  rw [Nat.add_zero] at h
  change runFrom (party next accept) ⟨n, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length k tr ψ = _
  rw [show tail.1 ++ tail.2 = (remapProver P E).steps from placedMBQCSteps_full_remap base work copies hd hw, h]
  exact runFrom_placed_marginal P E next accept 0 k tr ψ

/-- Once a routed prefix branch has an ideal active data marginal, the
actual placed MBQC continuation sees exactly the keyed compact input with
fresh zero scratch and the original prefix Born weight. -/
theorem runFrom_placedMBQC_after_prefix {m : ℕ} (base : ℕ) (copies : List MBQCDimensions)
    (fits : base + mbqcVertexCount copies ≤ m)
    (front : List (RoundStep (m + mbqcVertexCount copies * 7)))
    (next : Transcript → Str) (accept : Transcript → Bool) (k : ℕ) (tr : Transcript)
    (ψ : QState m) (initial : QState (mbqcVertexCount copies)) (weight : ℝ)
    (hMarginal : referenceMarginal (wireOffset base fits) (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec initial (star initial)) :
    let total := mbqcVertexCount copies
    let n := m + total * 7
    let p := placedMBQCSteps (n := n) base m copies fits (Nat.le_refl n)
    runFrom (party next accept) ⟨n, front ++ (p.1 ++ p.2)⟩ (some [true]) front.length k tr
      (appendZeroState ψ (total * 7)) =
      weight * runFrom (party next accept) (compactMBQCProver copies) (some [true]) 0 k tr
        (appendZeroState initial (total * 7)) := by
  let total := mbqcVertexCount copies
  let n := m + total * 7
  let E := appendScratchPlacement (wireOffset base fits) (total * 7)
  let P := compactMBQCProver copies
  let p := placedMBQCSteps (n := n) base m copies fits (Nat.le_refl n)
  have hEmbed : E = mbqcSplitPlacement (n := n) total base m fits (Nat.le_refl _) :=
    mbqcSplitPlacement_appendScratch m total base fits
  have hSteps : p.1 ++ p.2 = (remapProver P E).steps := by
    rw [hEmbed]
    exact placedMBQCSteps_full_remap base m copies fits (Nat.le_refl n)
  change runFrom (party next accept) ⟨n, front ++ (p.1 ++ p.2)⟩ (some [true]) front.length k tr
    (appendZeroState ψ (total * 7)) = _
  rw [hSteps]
  exact runFrom_placed_rankOne_after_prefix P E front next accept k tr (appendZeroState ψ (total * 7))
    (appendZeroState initial (total * 7)) weight
    (referenceMarginal_appendZero_rankOne (wireOffset base fits) _ ψ initial weight hMarginal)

/-- The ideal retained branch feeds the actual appended MBQC program
directly, with the literal per-vertex private key, its original Bell
report weight and all workspace initialized exactly to zero. -/
theorem rspIdealRoutedReply_MBQCContinuation {n r : ℕ} [NeZero r]
    (log : RSPAttemptLog) (hKeep : r * r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (data : ℕ) (hOrder : ∀ v, (output v).val = data + (rspTagVertexOrder r v).val)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v, j)) b) = unused x)
    (raw keyTape : Str) (copies : List MBQCDimensions) (hCount : mbqcVertexCount copies ≤ r * r)
    (fits : data + mbqcVertexCount copies ≤ n)
    (front : List (RoundStep (n + mbqcVertexCount copies * 7)))
    (next : Transcript → Str) (accept : Transcript → Bool) (rounds : ℕ) (tr : Transcript) :
    let total := mbqcVertexCount copies
    let width := n + total * 7
    let tail := placedMBQCSteps (n := width) data n copies fits (Nat.le_refl width)
    let tag := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let ψ : QState n := fun x => if tag.outW.map x = raw then runLayered tag.circ input x else 0
    runFrom (party next accept) ⟨width, front ++ (tail.1 ++ tail.2)⟩ (some [true]) front.length rounds tr
      (appendZeroState ψ (total * 7)) =
      bornWeight ψ * runFrom (party next accept) (compactMBQCProver copies) (some [true]) 0 rounds tr
        (appendZeroState (rspMBQCPaddedInput log total keyTape) (total * 7)) := by
  let total := mbqcVertexCount copies
  let out := (rspTagVertexOrder r).symm.toEmbedding.trans output
  let active := (Fin.castLEEmb hCount).trans out
  have hActive : active = wireOffset data fits := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (output ((rspTagVertexOrder r).symm (Fin.castLE hCount i))).val = data + i.val
    simp only [hOrder, Equiv.apply_symm_apply, Fin.val_castLE]
  let tag := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
  let input := chronologicalBankInput r log hKeep hb hn bank unused
  let ψ : QState n := fun x => if tag.outW.map x = raw then runLayered tag.circ input x else 0
  let initial := rspMBQCPaddedInput log total keyTape
  have hMarginal : referenceMarginal active (Matrix.vecMulVec ψ (star ψ)) =
      (bornWeight ψ : ℂ) • Matrix.vecMulVec initial (star initial) :=
    rspIdealRoutedReply_activeMBQC log hKeep hCount hb hn bank output hOutput unused hUnused raw keyTape
  rw [hActive] at hMarginal
  exact runFrom_placedMBQC_after_prefix data copies fits front next accept rounds tr ψ initial (bornWeight ψ) hMarginal

end

end QSampVerif.HNTest.NativeMeasurement
