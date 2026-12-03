import Theorems.Lem_QSampVerif_RSPIndependentForcedAxes
import Theorems.Lem_QSampVerif_RSPMarkedDefectRecord

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two separate axis fields stay private. The first generates the
intended retained label, and the second supplies the auxiliary request
for a forced family only. -/
def independentMarkedPreparationCodeInput (mode : RSPComputationMode) (equator : Fin 4)
    (choice : Fin 21) {bits : ℕ} (original fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [unary (markedModeIndex (mode,equator)).val,
    tup [unary choice.val,tup [List.ofFn original,List.ofFn fresh]]]

private theorem independentMarkedReadout_fixed_polytime (mode : RSPComputationMode) (equator : Fin 4)
    (choice : Fin 21) (read : SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        f (tup [List.ofFn original,List.ofFn fresh]) =
          read (independentMarkedAxes choice W (sampleRSPTagAxes bits fresh)) := by
  obtain ⟨left, hLeft, hL⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨right, hRight, hR⟩ := tupField_polytime (1 : Fin 2)
  have hOriginal : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        f (tup [List.ofFn original,List.ofFn fresh]) =
          read (rspPreparationAxes mode equator (sampleRSPTagAxes bits original)) := by
    obtain ⟨f, hf, he⟩ := rspPreparationReadout_polytime mode equator read
    refine ⟨f ∘ left, hf.comp hLeft, ?_⟩
    intro bits original fresh
    have hRead : left (tup [List.ofFn original,List.ofFn fresh]) = List.ofFn original :=
      hL ![List.ofFn original,List.ofFn fresh]
    rw [Function.comp_apply,hRead,he]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i : Fin 19 => ?_)) choice
  · exact hOriginal
  · exact hOriginal
  · obtain ⟨f, hf, he⟩ := independentForcedAxes_readout_polytime i read
    refine ⟨f ∘ right, hf.comp hRight, ?_⟩
    intro bits original fresh
    have hRead : right (tup [List.ofFn original,List.ofFn fresh]) = List.ofFn fresh :=
      hR ![List.ofFn original,List.ofFn fresh]
    rw [Function.comp_apply,hRead,he]
    rfl

/-- The selected inner axes support any bounded-stack readout, including
the exact plaintext and the exact G/B diagnosis axes. -/
theorem independentMarkedReadout_polytime (read : Fin 21 → SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (mode : RSPComputationMode) (equator : Fin 4)
      (choice : Fin 21) (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        f (independentMarkedPreparationCodeInput mode equator choice original fresh) =
          read choice (independentMarkedAxes choice W (sampleRSPTagAxes bits fresh)) := by
  choose row hRow hR using (fun (j : Fin 8) (c : Fin 21) =>
    independentMarkedReadout_fixed_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2 c (read c))
  choose branch hBranch hB using (fun j : Fin 8 => finiteProgramChoice_polytime (row j) (hRow j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime branch hBranch
  refine ⟨run,hRun,?_⟩
  intro mode equator choice bits original fresh
  rw [independentMarkedPreparationCodeInput,hr,hB,hR]
  simp only [Equiv.symm_apply_apply]

/-- One uniform two-field program emits the exact framed question and
the matching native axis code, so encryption and diagnosis cannot
disagree on which fresh axes were used. -/
theorem independentMarkedPreparationCodes_polytime (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (mode : RSPComputationMode) (equator : Fin 4)
      (choice : Fin 21) (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        let a := sampleRSPTagAxes bits fresh
        let q := independentMarkedQuestion reference choice W a
        f (independentMarkedPreparationCodeInput mode equator choice original fresh) =
          tup [q.fixedCode (Question.frameWidth 9),markedDefectAxesCode (independentMarkedAxes choice W a)] := by
  let read (c : Fin 21) (axes : SourceAxisRequest) :=
    tup [(if c = 1 then reference else preparationQuestion 9 axes).fixedCode (Question.frameWidth 9),
      markedDefectAxesCode axes]
  exact independentMarkedReadout_polytime read

end QSampVerif.HNTest
