import Theorems.Lem_QSampVerif_ProtocolRosterFromTape

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval

/-- The secret first-endpoint order from each original private run tape. -/
def protocolDistillationOrderTable (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) : List Bool :=
  (protocolPreparationRunTapes lam C first raw).map (fun w => w.getD 0 false)

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

theorem protocolDistillationOrderTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw,
      f (tup [commonInput lam C,unary first,raw]) =
        tup ((protocolDistillationOrderTable lam C first raw).map fun b => [b]) := by
  obtain ⟨runs,hRuns,hr⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨field,hField,hf⟩ := tupField_polytime (2 : Fin 4)
  let step (s : Option Bool) (b : Bool) := s.or (some b)
  let first := fun w : Str => [(w.foldl step none).getD false]
  have hFirst : PolyTimeComputable first :=
    FiniteStateReadout.polytime step (fun s => [s.getD false]) none
  have hFold (w : Str) (s : Option Bool) : w.foldl step s = s.or w.head? := by
    induction w generalizing s with
    | nil => cases s <;> rfl
    | cons b bs ih => rw [List.foldl_cons,ih]; cases s <;> rfl
  have hFirst' (w : Str) : first w = [w.getD 0 false] := by
    change [(w.foldl step none).getD false] = _
    rw [hFold]
    cases w <;> rfl
  obtain ⟨emit,hEmit,he⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hFirst)
  refine ⟨fun w => emit (field (runs w)),hEmit.comp (hField.comp hRuns),?_⟩
  intro lam C firstIndex raw
  let w := tup [commonInput lam C,unary firstIndex,raw]
  let tapes := protocolPreparationRunTapes lam C firstIndex raw
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let jobs := protocolPreparationJobs lam C
  let header := tup [runPlanHeader v depth bits,List.ofFn (protocolPermutationTape lam C firstIndex raw)]
  have hRun : runs w = tup [header,preparationJobsCode jobs,tup tapes,unary jobs.length] := hr lam C firstIndex raw
  have hAt : field (runs w) = tup tapes := by
    rw [hRun]
    exact hf ![header,preparationJobsCode jobs,tup tapes,unary jobs.length]
  change emit (field (runs w)) = _
  rw [hAt,he]
  simp only [protocolDistillationOrderTable,tup,List.map_map,List.flatMap_map,Function.comp_def,hFirst']
  rfl

end QSampVerif
