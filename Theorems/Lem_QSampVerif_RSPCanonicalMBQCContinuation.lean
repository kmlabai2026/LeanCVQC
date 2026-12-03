import Theorems.Lem_QSampVerif_RSPAdaptiveContinuationEffect
import Theorems.Lem_QSampVerif_RSPCompactMBQCHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

namespace CanonicalMBQC

abbrev work (r : ℕ) (copies : List MBQCDimensions) : ℕ :=
  r*r + mbqcVertexCount copies * 7

abbrev width (r : ℕ) (copies : List MBQCDimensions) : ℕ :=
  r*r*9 + work r copies

def original (r : ℕ) (copies : List MBQCDimensions) : (Fin (r*r) × Fin 9) ↪ Fin (width r copies) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))

def output (r : ℕ) [NeZero r] (copies : List MBQCDimensions) : RSPTagVertex r ↪ Fin (width r copies) :=
  (rspTagVertexOrder r).toEmbedding.trans (wireOffset (r*r*9) (by unfold width work; omega))

private theorem disjoint (copies : List MBQCDimensions) (i : Fin (r*r) × Fin 9) (v : RSPTagVertex r) :
    original r copies i ≠ output r copies v := by
  intro h
  have he := congrArg Fin.val h
  have hi := (finProdFinEquiv i).isLt
  change (finProdFinEquiv i).val = r*r*9 + (rspTagVertexOrder r v).val at he
  omega

def tag (r : ℕ) [NeZero r] (copies : List MBQCDimensions) : RoundStep (width r copies) :=
  rspTagRoutedStep (original r copies) (rspTagVertexOrder r).toEmbedding (output r copies) (disjoint copies)

def tail {r : ℕ} (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r) :
    List (RoundStep (width r copies)) × List (RoundStep (width r copies)) :=
  placedMBQCSteps (r*r*9) (r*r*9+r*r) copies (by omega) (by unfold width work; omega)

def steps (r : ℕ) [NeZero r] (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r) :
    List (RoundStep (width r copies)) :=
  tag r copies :: ((tail copies hCopies).1 ++ (tail copies hCopies).2)

private def nextWithBell (next : Transcript → Str) (tr : Transcript) : Str :=
  if tr = [] then [] else next tr

private def acceptWithBell (log : RSPAttemptLog) (accept : Transcript → Bool) (tr : Transcript) : Bool :=
  match tr with
  | [] => false
  | (_, raw) :: _ => rspTagReplyAccepted r log raw && accept tr

/-- The retained physical program is the literal routed Bell readout
followed by the placed native copies. The later decision includes the
original private Bell predicate on the first raw report. -/
def continuation (r : ℕ) [NeZero r] (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r)
    (next : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Str)
    (accept : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Bool) :
    RetainedContinuation r (work r copies) where
  steps := steps r copies hCopies
  next := fun axes labels => nextWithBell (next axes labels)
  accept := fun axes labels => acceptWithBell (r := r) (rspTagLabelLog r axes (fun i => List.ofFn (labels i))) (accept axes labels)
  startTranscript := []

/-- For each fixed retained input, the canonical total effect is
exactly the sum over the literal Bell projections and the adaptive
compact MBQC continuation on their ordered data and work marginal. -/
theorem effect_eq_marginal_sum (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r)
    (next : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Str)
    (accept : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Bool)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (ψ : QState (r*r*9)) :
    let T := continuation r copies hCopies next accept
    let first := tag r copies
    let rest := (tail copies hCopies).1 ++ (tail copies hCopies).2
    let w := mbqcVertexCount copies
    let E := mbqcSplitPlacement (n := width r copies) w (r*r*9) (r*r*9+r*r)
      (by omega) (by unfold width work; omega)
    let P := compactMBQCProver copies
    let send := T.next (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
    let flag := T.accept (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
    let φ := runLayered first.circ (appendZeroState ψ (work r copies))
    (quad (T.effect log) ψ).re =
      ∑ a : Qubits first.outW.length,
        ((adaptiveEffect P send flag 0 rest.length [([],List.ofFn a)]) *
          referenceMarginal E (Matrix.vecMulVec (project first.outW a φ) (star (project first.outW a φ)))).trace.re := by
  let T := continuation r copies hCopies next accept
  let first := tag r copies
  let rest := (tail copies hCopies).1 ++ (tail copies hCopies).2
  let w := mbqcVertexCount copies
  let E := mbqcSplitPlacement (n := width r copies) w (r*r*9) (r*r*9+r*r)
    (by omega) (by unfold width work; omega)
  let P := compactMBQCProver copies
  let send := T.next (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let flag := T.accept (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let φ := runLayered first.circ (appendZeroState ψ (work r copies))
  let prover : Prover := ⟨width r copies,first::rest⟩
  have hSend : send [] = [] := rfl
  have hInput : first.inW = [] := rfl
  have hZero {m : ℕ} (y : QState m) : loadX [] (padEnc []) y = y := by
    funext x
    change y (fun i => xor (x i) false) = y x
    simp
  have hCoin (x : ℝ) : (∑ _ : Qubits 0, x) = x := by simp
  refine (T.effect_run log hKeep ψ).trans ?_
  change runFrom (party send flag) prover (some [true]) 0 (rest.length+1) [] (appendZeroState ψ (work r copies)) = _
  simp only [runFrom,party,pow_zero,inv_one,one_mul,prover,List.getElem?_cons_zero,List.nil_append,hSend,hInput]
  change (∑ _ : Qubits 0, ∑ a : Qubits first.outW.length,
      runFrom (party send flag) prover (some [true]) 1 rest.length [([],List.ofFn a)]
        (project first.outW a (runLayered first.circ (loadX [] (padEnc []) (appendZeroState ψ (work r copies)))))) = _
  rw [hCoin,hZero]
  apply Finset.sum_congr rfl
  intro a _
  exact runFrom_placedMBQC_marginal_after_prefix (r*r*9) (r*r*9+r*r)
    copies (by omega) (by unfold width work; omega) [first] send flag rest.length
    [([],List.ofFn a)] (project first.outW a φ)

end CanonicalMBQC

end

end QSampVerif.HNTest.NativeMeasurement
