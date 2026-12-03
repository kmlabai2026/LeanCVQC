import Theorems.Lem_QSampVerif_ProtocolRosterFromTape
import Theorems.Lem_QSampVerif_PriorityShuffleTape

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The same private permutation that the preparation circuits apply to
every encoded block is used to interpret all authenticated reports. -/
noncomputable def protocolPrivatePermutation (lam : ℕ) (C : TargetCircuit) (first : ℕ) (raw : Str) :
    Equiv.Perm (Fin (3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))) :=
  priorityOrder (priorityTapeEquiv _ _ (protocolPermutationTape lam C first raw))

private theorem privatePermutationTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v ell bits (tape : Qubits ((3*7^v)*(2*(3*7^v)+bits))),
      f (tup [runPlanHeader v ell bits,List.ofFn tape]) =
        wireList (List.ofFn (priorityOrder (priorityTapeEquiv (3*7^v) (2*(3*7^v)+bits) tape))) := by
  obtain ⟨shuffle,hShuffle,hs⟩ := priorityShuffleFromTape_polytime
  obtain ⟨coordinates,hCoordinates,hc⟩ := mul (constant 3) (argument (0 : Fin 1))
  obtain ⟨size,hSize,hz⟩ := add (mul (constant 2) (argument (0 : Fin 2))) (argument 1)
  choose pair hPair hP using (fun i : Fin 2 => tupField_polytime i)
  choose value hValue hV using (fun i : Fin 4 => tupField_polytime i)
  let block := value 0 ∘ pair 0
  have hBlock : PolyTimeComputable block := (hValue 0).comp (hPair 0)
  let n := coordinates ∘ selfDelim ∘ block
  have hN : PolyTimeComputable n := hCoordinates.comp (StringTransducers.selfDelim_polytime.comp hBlock)
  let precision := value 1 ∘ pair 0
  have hPrecision : PolyTimeComputable precision := (hValue 1).comp (hPair 0)
  let width (w : Str) := size (tup [n w,precision w])
  have hWidth : PolyTimeComputable width := hSize.comp (hN.tup2 hPrecision)
  let empty := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  let seed (w : Str) := tup [pair 1 w,empty w,width w]
  have hSeed : PolyTimeComputable seed := by
    apply tuple_polytime [pair 1,empty,width]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 1
    · exact hEmpty
    · exact hWidth
  refine ⟨fun w => shuffle (tup [seed w,n w]),hShuffle.comp (hSeed.tup2 hN),?_⟩
  intro v ell bits tape
  let header := runPlanHeader v ell bits
  let w := tup [header,List.ofFn tape]
  let a : Fin 4 → Str := ![unary (7^v),unary bits,unary (4^ell),unary (14^ell)]
  have h0 : pair 0 w = header := hP 0 ![header,List.ofFn tape]
  have h1 : pair 1 w = List.ofFn tape := hP 1 ![header,List.ofFn tape]
  have hBlockEq : block w = unary (7^v) := by
    change value 0 (pair 0 w) = _
    rw [h0]
    exact hV 0 a
  have hPrecisionEq : precision w = unary bits := by
    change value 1 (pair 0 w) = _
    rw [h0]
    exact hV 1 a
  have hNof (b : ℕ) : coordinates (selfDelim (unary b)) = unary (3*b) := by
    simpa only [input,List.ofFn_succ,List.ofFn_zero,Matrix.cons_val_zero,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using hc ![b]
  have hNEq : n w = unary (3*7^v) := by
    change coordinates (selfDelim (block w)) = _
    rw [hBlockEq,hNof]
  have hWidthEq : width w = unary (2*(3*7^v)+bits) := by
    change size (tup [n w,precision w]) = _
    rw [hNEq,hPrecisionEq]
    exact hz ![3*7^v,bits]
  have hSeedEq : seed w = tup [List.ofFn tape,unary 0,unary (2*(3*7^v)+bits)] := by
    have he : w.flatMap (fun _ => ([] : Str)) = [] := List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    have hh : empty w = unary 0 := by
      simp only [empty,StringTransducers.rewriteBits,he,List.append_nil]
      rfl
    change tup [pair 1 w,empty w,width w] = _
    rw [h1,hh,hWidthEq]
  change shuffle (tup [seed w,n w]) = _
  rw [hSeedEq,hNEq,hs]
  simp only [wireList,List.map_ofFn]
  rfl

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- Read the exact ordered permutation chart directly from the full
private tape and the same public boundary as the preparation compiler. -/
theorem protocolPrivatePermutationTable_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C first raw, f (tup [commonInput lam C,unary first,raw]) =
      wireList (List.ofFn (protocolPrivatePermutation lam C first raw)) := by
  obtain ⟨input,hInput,hi⟩ := protocolRosterInputFromTape_polytime
  obtain ⟨firstField,hFirst,hf⟩ := TupleFieldEmitter.extractField_polytime 0
  obtain ⟨chart,hChart,hc⟩ := privatePermutationTable_polytime
  refine ⟨chart ∘ firstField ∘ input,hChart.comp (hFirst.comp hInput),?_⟩
  intro lam C first raw
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let ell := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  let tape := protocolPermutationTape lam C first raw
  let header := tup [runPlanHeader v ell bits,List.ofFn tape]
  let js := protocolPreparationJobs lam C
  let tail := tup [preparationJobsCode js,tup (protocolPreparationRunTapes lam C first raw),unary js.length]
  let w := tup [commonInput lam C,unary first,raw]
  have hPacked : input w = tup [] ++ selfDelim header ++ tail := hi lam C first raw
  have hHeader : firstField (input w) = header := (congrArg firstField hPacked).trans (hf [] rfl header tail)
  have hResult : chart header = wireList (List.ofFn (protocolPrivatePermutation lam C first raw)) := hc v ell bits tape
  exact (congrArg chart hHeader).trans hResult

end QSampVerif
