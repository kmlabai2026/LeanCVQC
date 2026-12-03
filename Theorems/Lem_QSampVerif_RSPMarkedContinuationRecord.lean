import Theorems.Lem_QSampVerif_NativeMarkedContinuationDispatch

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic NativeLabel NativeFiniteChoice HonestSourceEval

/-- The continuation reuses the original requested mode and tag coin fields,
and reads the independent twirl bits and the original full family outcome. -/
def rspMarkedContinuationInput (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily)
    (mode : RSPComputationMode) (equator : Fin 4) {bits : ℕ} (tags : Qubits (tagSampleBits bits))
    (twirl : Qubits 19) (phase : Bool) : Str :=
  tup [rspMarkedPolicyWord prior d marked family, unary (markedModeIndex (mode, equator)).val,
    List.ofFn tags, List.ofFn twirl ++ [phase]]

/-- The same bounded-stack program writes the literal 54 control bits of
any marked continuation. The output is sufficient for the native selector. -/
theorem rspMarkedContinuationRecord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily)
        (mode : RSPComputationMode) (equator : Fin 4) {bits : ℕ} (tags : Qubits (tagSampleBits bits))
        (twirl : Qubits 19) (phase : Bool),
        let choice : MarkedContinuationSetting := ⟨sourceSubstitution prior d marked family,
          rspPreparationAxes mode equator (sampleRSPTagAxes bits tags), twirl, phase⟩
        f (rspMarkedContinuationInput prior d marked family mode equator tags twirl phase) = List.ofFn choice.record := by
  obtain ⟨policy, hPolicy, hp⟩ := rspMarkedPolicyFunction_polytime (fun p => List.ofFn (markedContinuationPolicyCode p))
  obtain ⟨axis, hAxis, ha⟩ := rspMarkedDefectAxesCode_polytime
  choose field hField hf using (fun j : Fin 4 => tupField_polytime j)
  let original (w : Str) := tup [field 1 w, tup [unary (0 : Fin 21).val, field 2 w]]
  have hZero : PolyTimeComputable (fun _ : Str => unary (0 : Fin 21).val) := by
    have hEq : StringTransducers.rewriteBits [] [] (fun _ => []) = (fun _ : Str => unary (0 : Fin 21).val) := by
      funext w
      simp [StringTransducers.rewriteBits, unary]
    exact hEq ▸ StringTransducers.rewriteBits_polytime ..
  have hOriginal : PolyTimeComputable original := (hField 1).tup2 (hZero.tup2 (hField 2))
  refine ⟨fun w => policy (field 0 w) ++ axis (original w) ++ field 3 w,
    ((hPolicy.comp (hField 0)).append (hAxis.comp hOriginal)).append (hField 3), ?_⟩
  intro prior d marked family mode equator bits tags twirl phase
  let input := rspMarkedContinuationInput prior d marked family mode equator tags twirl phase
  let t : MarkedContinuationSetting := ⟨sourceSubstitution prior d marked family,
    rspPreparationAxes mode equator (sampleRSPTagAxes bits tags), twirl, phase⟩
  have hRead (j : Fin 4) : field j input = (![rspMarkedPolicyWord prior d marked family,
      unary (markedModeIndex (mode, equator)).val, List.ofFn tags, List.ofFn twirl ++ [phase]] : Fin 4 → Str) j :=
    hf j ![rspMarkedPolicyWord prior d marked family, unary (markedModeIndex (mode, equator)).val,
      List.ofFn tags, List.ofFn twirl ++ [phase]]
  change policy (field 0 input) ++ axis (original input) ++ field 3 input = List.ofFn t.record
  rw [t.record_asList]
  simp only [original, hRead]
  change policy (rspMarkedPolicyWord prior d marked family) ++
      axis (tup [unary (markedModeIndex (mode, equator)).val, tup [unary (0 : Fin 21).val, List.ofFn tags]]) ++
      (List.ofFn twirl ++ [phase]) = _
  rw [hp, ha mode equator 0 bits tags]
  rfl

end QSampVerif.HNTest
