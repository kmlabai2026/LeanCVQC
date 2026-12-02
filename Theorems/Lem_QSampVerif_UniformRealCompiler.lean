import Theorems.Lem_QSampVerif_SourceGateCompiler
import Theorems.Lem_QSampVerif_TupleSharedHeader

set_option autoImplicit false

namespace QSampVerif.RealCompilerLayout

open QAlgorithms.Complexity

private theorem encode_records {n : ℕ} (bits : ℕ) (tWord : List (RealInstr (width bits)))
    (word : List (Instr n)) (f : Str → Str)
    (hGate : ∀ g : Instr n,
      f (SourceGateCompiler.request bits (PhysicalEmitter.encodeWord tWord) g) =
        PhysicalEmitter.encodeWord (compileRealInstr bits tWord g)) :
    (word.map (SourceGateCompiler.request bits (PhysicalEmitter.encodeWord tWord))).flatMap f =
      PhysicalEmitter.encodeWord (compileRealCircuit bits tWord word) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.flatMap_cons, hGate g, ih]
    simp only [compileRealCircuit, PhysicalEmitter.encodeWord, List.flatMap_cons, List.flatMap_append]

/-- The exact H/CCZ compiler serializes an arbitrary target word in polynomial time.
The register width, precision, target instructions, and local T word all come from
one published verifier input. -/
theorem compiledTargetWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = PhysicalEmitter.encodeWord (compiledTargetWord lam C) := by
  obtain ⟨header, hHeader, hh⟩ := SourceGateCompiler.header_polytime
  obtain ⟨records, hRecords, hr⟩ := SourceGateRecords.normalizedCommonInput_polytime
  obtain ⟨join, hJoin, hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨gate, hGate, hg⟩ := SourceGateCompiler.compileGate_polytime
  obtain ⟨map, hMap, hm⟩ := StackMachineComposition.TupleMap.map_polytime hGate
  let input (w : Str) := selfDelim (header w) ++ records w
  have hInput : PolyTimeComputable input := (StringTransducers.selfDelim_polytime.comp hHeader).append hRecords
  refine ⟨map ∘ (join ∘ input), hMap.comp (hJoin.comp hInput), fun lam C => ?_⟩
  let b := targetTicketBits lam C
  let t := amplifiedTWord b
  change map (join (selfDelim (header (commonInput lam C)) ++ records (commonInput lam C))) = _
  rw [hh, hr, hj, hm, List.map_map]
  change (C.circ.flatten.map (SourceGateCompiler.request b (PhysicalEmitter.encodeWord t))).flatMap gate = _
  exact encode_records b t C.circ.flatten gate (hg C.n b t)

/-- The verified realification is a uniform polynomial-time transformation between
published target descriptions, including the native gate field and original readout. -/
theorem compiledTargetCircuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (lam : ℕ) (C : TargetCircuit),
      f (commonInput lam C) = (compiledTargetCircuit lam C).encode :=
  TicketPrecisionEmitter.compiledTargetCode_polytime_ofRealCode compiledTargetWord_polytime

end QSampVerif.RealCompilerLayout
