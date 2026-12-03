import Theorems.Lem_QSampVerif_RSPCompactMBQCHandoff
import Theorems.Lem_QSampVerif_RSPRecordedMarginal

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open scoped Matrix Classical

noncomputable section

/-- A placed branch whose incoming register has a weighted pure density
has the same transcript and retains that weight on the compact output. -/
theorem placedTailPath_of_rankOne {n : ℕ} (P : Prover) (e : Fin P.n ↪ Fin n) (front : List (RoundStep n))
    (next : Transcript → Str) (i k : ℕ) (tr : Transcript) (a : Path P i k) (ψ : QState n)
    (base : QState P.n) (mass : ℂ)
    (hInput : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = mass • Matrix.vecMulVec base (star base)) :
    let full := adaptivePath (placedTail P e front) next (front.length+i) k (placedTailPath P e front i k a) tr ψ
    let compact := adaptivePath P next i k a tr base
    full.1 = compact.1 ∧ referenceMarginal e (Matrix.vecMulVec full.2 (star full.2)) =
      mass • Matrix.vecMulVec compact.2 (star compact.2) := by
  intro full compact
  let records := adaptiveRecords P next i k a tr
  let K := recordedPathOperator records
  refine ⟨?_,?_⟩
  · dsimp only [full,compact]
    rw [adaptivePath_eq_replay,adaptivePath_eq_replay,placedTailPath_records,List.map_map]
    rfl
  · have hDensity := referenceMarginal_placedTailPath P e front next i k a tr ψ
    change referenceMarginal e (Matrix.vecMulVec full.2 (star full.2)) = K * _ * Kᴴ at hDensity
    rw [hDensity,hInput,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
      recordedPathOperator_mulVec]
    rw [show compact.2 = records.foldl replayRecord base from congrArg Prod.snd (adaptivePath_eq_replay P next i k a tr base)]

/-- The ideal retained Bell report hands the original copy continuation
the exact weighted keyed density with fresh work. At every subsequent raw
copy transcript its output density is the compact copy branch's density. -/
theorem rspIdealRoutedReply_MBQCPaths {n r : ℕ} [NeZero r]
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (data : ℕ) (hOrder : ∀ v, (output v).val = data + (rspTagVertexOrder r v).val)
    (unused : QState n)
    (hUnused : ∀ x (v : RSPTagVertex r) (j : Fin 9) b,
      unused (Function.update x (bank ((rspTagChosenAttempts r log hKeep hb hn) v,j)) b) = unused x)
    (raw keyTape : Str) (copies : List MBQCDimensions) (hCount : mbqcVertexCount copies ≤ r*r)
    (fits : data+mbqcVertexCount copies ≤ n)
    (front : List (RoundStep (n+mbqcVertexCount copies*7)))
    (next : Transcript → Str) (k : ℕ) (tr : Transcript) :
    let total := mbqcVertexCount copies
    let width := n+total*7
    let e := mbqcSplitPlacement (n := width) total data n fits le_rfl
    let tail := placedMBQCSteps (n := width) data n copies fits le_rfl
    let tag := rspTagRoutedStep bank (rspTagChosenAttempts r log hKeep hb hn) output hOutput
    let input := chronologicalBankInput r log hKeep hb hn bank unused
    let tagged : QState n := fun x => if tag.outW.map x = raw then runLayered tag.circ input x else 0
    let P := compactMBQCProver copies
    let actual : Prover := ⟨width,front ++ (tail.1 ++ tail.2)⟩
    ∃ index : Path P 0 k ≃ Path actual front.length k, ∀ a : Path P 0 k,
      let full := adaptivePath actual next front.length k (index a) tr (appendZeroState tagged (total*7))
      let compact := adaptivePath P next 0 k a tr (appendZeroState (rspMBQCPaddedInput log total keyTape) (total*7))
      full.1 = compact.1 ∧ referenceMarginal e (Matrix.vecMulVec full.2 (star full.2)) =
        (bornWeight tagged : ℂ) • Matrix.vecMulVec compact.2 (star compact.2) := by
  intro total width e tail tag input tagged P actual
  let active := (Fin.castLEEmb hCount).trans ((rspTagVertexOrder r).symm.toEmbedding.trans output)
  have hActive : active = wireOffset data fits := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (output ((rspTagVertexOrder r).symm (Fin.castLE hCount i))).val = data+i.val
    simp only [hOrder,Equiv.apply_symm_apply,Fin.val_castLE]
  have hInitial := rspIdealRoutedReply_activeMBQC log hKeep hCount hb hn bank output hOutput unused hUnused raw keyTape
  change referenceMarginal active (Matrix.vecMulVec tagged (star tagged)) = _ at hInitial
  rw [hActive] at hInitial
  have hInput := referenceMarginal_appendZero_rankOne (wireOffset data fits) (total*7) tagged
    (rspMBQCPaddedInput log total keyTape) (bornWeight tagged) hInitial
  rw [mbqcSplitPlacement_appendScratch] at hInput
  have hActual : (placedTail P e front).steps = actual.steps := by
    change front ++ (remapProver P e).steps = front ++ (tail.1 ++ tail.2)
    rw [placedMBQCSteps_full_remap data n copies fits le_rfl]
  have hFor (steps : List (RoundStep width)) (hSteps : (placedTail P e front).steps = steps)
      (clock : ℕ) (hClock : front.length+0 = clock) :
      ∃ index : Path P 0 k ≃ Path (⟨width,steps⟩ : Prover) clock k, ∀ a : Path P 0 k,
        let full := adaptivePath ⟨width,steps⟩ next clock k (index a) tr (appendZeroState tagged (total*7))
        let compact := adaptivePath P next 0 k a tr (appendZeroState (rspMBQCPaddedInput log total keyTape) (total*7))
        full.1 = compact.1 ∧ referenceMarginal e (Matrix.vecMulVec full.2 (star full.2)) =
          (bornWeight tagged : ℂ) • Matrix.vecMulVec compact.2 (star compact.2) := by
    subst steps clock
    exact ⟨placedTailPath P e front 0 k,fun a => placedTailPath_of_rankOne P e front next 0 k tr a _ _ _ hInput⟩
  exact hFor actual.steps hActual front.length (Nat.add_zero _)

end

end QSampVerif.HNTest.NativeMeasurement
