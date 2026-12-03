import Theorems.Lem_QSampVerif_RSPCanonicalIdealBell
import Theorems.Lem_QSampVerif_RSPCopyTerminalDensity

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

/-- The ordered compact data and scratch bank used by the canonical
retained computation. -/
def compactPlacement (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    Fin (compactMBQCProver copies).n ↪ Fin (width r copies) :=
  mbqcSplitPlacement (mbqcVertexCount copies) (r*r*9) (r*r*9+r*r)
    (Nat.add_le_add_left hM _) (by unfold width work; omega)

theorem steps_eq_placedTail (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    steps r copies hM =
      (placedTail (compactMBQCProver copies) (compactPlacement copies hM) [tag r copies]).steps := by
  change tag r copies :: ((tail copies hM).1 ++ (tail copies hM).2) =
    tag r copies :: ((compactMBQCProver copies).steps.map (remapStep (compactPlacement copies hM)))
  exact congrArg (tag r copies :: ·)
    (placedMBQCSteps_full_remap (r*r*9) (r*r*9+r*r) copies (Nat.add_le_add_left hM _)
      (by unfold width work; omega))

@[simp] theorem steps_length (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    (steps r copies hM).length = (compactMBQCProver copies).steps.length+1 := by
  rw [steps_eq_placedTail copies hM]
  change (tag r copies :: (compactMBQCProver copies).steps.map (remapStep (compactPlacement copies hM))).length = _
  simp

private theorem bornWeight_of_marginal {n k : ℕ} (place : Fin k ↪ Fin n) (ψ : QState n)
    (u : QState k) (c : ℝ)
    (h : referenceMarginal place (Matrix.vecMulVec ψ (star ψ)) =
      (c : ℂ) • Matrix.vecMulVec u (star u)) :
    bornWeight ψ = c * bornWeight u := by
  have hBorn {m : ℕ} (z : QState m) :
      (quad (1 : Matrix (Qubits m) (Qubits m) ℂ) z).re = bornWeight z := by
    simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  have hTrace := congrArg Complex.re (referenceMarginal_quad_trace place (1 : Matrix (Qubits k) (Qubits k) ℂ) ψ)
  let split := wireSubsetBasisEquiv place
  simp only [Complex.re_sum,hBorn,Matrix.one_mul,h] at hTrace
  have hWeight : (∑ s : {j : Fin n // j ∉ Set.range place} → Bool,
      bornWeight (fun x => ψ (split.symm (x,s)))) = bornWeight ψ := by
    unfold bornWeight
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p => ‖ψ (split.symm p)‖^2)]
    exact split.symm.sum_comp (fun x => ‖ψ x‖^2)
  rw [hWeight] at hTrace
  rw [hTrace]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply]
  have hSquare (z : ℂ) : z * star z = (‖z‖^2 : ℝ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  simp only [hSquare,← Finset.mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum,bornWeight]

/-- Split each literal canonical path into its original Bell report and
the compact MBQC path. Both refer to the same transcript and reduced
state, with the latter scaled by the Born weight of that Bell report. -/
theorem idealPaths_compactMarginal (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9)
    (scale : ℂ) (keyTape : Str) (next : Transcript → Str) (hNext : next [] = []) (count : ℕ) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r,
      sourceBankAmplitude (axes (rspTagVertexOrder r v)) (labels (rspTagVertexOrder r v))
        (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    let m := mbqcVertexCount copies
    let place := compactPlacement copies hM
    let first := tag r copies
    let firstState := appendZeroState ψ (work r copies)
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    let compact := compactMBQCProver copies
    let full : Prover := ⟨width r copies,steps r copies hM⟩
    ∃ index : Qubits first.outW.length × Path compact 0 count ≃ Path full 0 (count+1),
      ∀ bell : Qubits first.outW.length, ∀ a : Path compact 0 count,
        let raw := List.ofFn bell
        let weight := bornWeight (rawResponse (some first) [] raw firstState)
        let actual := adaptivePath full next 0 (count+1) (index (bell,a)) [] firstState
        let expected := adaptivePath compact next 0 count a [([],raw)] initial
        actual.1 = expected.1 ∧
          referenceMarginal place (Matrix.vecMulVec actual.2 (star actual.2)) =
            (weight : ℂ) • Matrix.vecMulVec expected.2 (star expected.2) ∧
          bornWeight actual.2 = weight * bornWeight expected.2 := by
  intro log ψ m place first firstState initial compact full
  have hFor (rounds : List (RoundStep (width r copies)))
      (hRounds : (placedTail compact place [first]).steps = rounds) :
      let P : Prover := ⟨width r copies,rounds⟩
      ∃ index : Qubits first.outW.length × Path compact 0 count ≃ Path P 0 (count+1),
        ∀ bell : Qubits first.outW.length, ∀ a : Path compact 0 count,
          let raw := List.ofFn bell
          let weight := bornWeight (rawResponse (some first) [] raw firstState)
          let actual := adaptivePath P next 0 (count+1) (index (bell,a)) [] firstState
          let expected := adaptivePath compact next 0 count a [([],raw)] initial
          actual.1 = expected.1 ∧
            referenceMarginal place (Matrix.vecMulVec actual.2 (star actual.2)) =
              (weight : ℂ) • Matrix.vecMulVec expected.2 (star expected.2) ∧
            bornWeight actual.2 = weight * bornWeight expected.2 := by
    subst rounds
    intro P
    let index : Qubits first.outW.length × Path compact 0 count ≃ Path P 0 (count+1) :=
      (Equiv.refl _).prodCongr (placedTailPath compact place [first] 0 count)
    refine ⟨index,?_⟩
    intro bell a raw weight actual expected
    let post := rawResponse (some first) [] raw firstState
    have hActual : actual = adaptivePath P next 1 count (placedTailPath compact place [first] 0 count a)
        [([],raw)] post := by
      change adaptivePath P next 1 count (placedTailPath compact place [first] 0 count a)
        [(next [],raw)] (response (some first) (next []) firstState bell) = _
      rw [hNext,← rawResponse_reply (some first) [] bell firstState]
      rfl
    have hBell : referenceMarginal place (Matrix.vecMulVec post (star post)) =
        (weight : ℂ) • Matrix.vecMulVec initial (star initial) :=
      idealBell_compactMarginal copies hM axes labels scale raw keyTape
    rw [hActual]
    obtain ⟨hTrace,hDensity⟩ := placedTailPath_of_rankOne compact place [first] next 0 count [([],raw)] a
      post initial (weight : ℂ) hBell
    exact ⟨hTrace,hDensity,bornWeight_of_marginal place _ _ weight hDensity⟩
  exact hFor full.steps (steps_eq_placedTail copies hM).symm

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC
