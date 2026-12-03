import Theorems.Lem_QSampVerif_NativeEPR
import Theorems.Lem_QSampVerif_NativeCopySerialization
import Theorems.Lem_QSampVerif_NativeDynamicWireList
import Theorems.Lem_QSampVerif_NativeUnaryGateSerialization

set_option autoImplicit false

namespace QSampVerif.NativeEPR

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

variable {D : Type} {k : ℕ} {ambient : D → ℕ}

private def copyWires {n m : ℕ} (L : Wires n m) (i : Fin m) : Fin 2 ↪ Fin n :=
  NativeWireGather.pairEmbedding (L.input i) (L.reference i) (L.disjoint i i)

private theorem copyBlock {n m : ℕ} (L : Wires n m) :
    circuit L = singletonLayers [(List.ofFn L.input).map Instr.h] ++
      NativeCopySerialization.circuit (copyWires L) := by
  have h := NativeCopySerialization.circuit_eq_gather
    ({ input := L.input, output := L.reference, route := some, disjoint := L.disjoint } :
      NativeWireGather.Layout n m m) (fun _ => rfl)
  exact congrArg (fun tail => singletonLayers [(List.ofFn L.input).map Instr.h] ++ tail) h.symm

/-- A variable number of Bell pairs has a uniform native encoding whenever
both ordered wire addresses are polynomial-time unary functions. -/
theorem circuit_polytime (args : D → Fin k → ℕ) {count : (Fin k → ℕ) → ℕ} (hCount : HasProgram count)
    (L : ∀ d, Wires (ambient d) (count (args d)))
    (inputAddr refAddr : (Fin (k + 1) → ℕ) → ℕ)
    (hInput : HasProgram inputAddr) (hRef : HasProgram refAddr)
    (hi : ∀ d i, inputAddr (Fin.snoc (args d) i.val) = ((L d).input i).val)
    (hr : ∀ d i, refAddr (Fin.snoc (args d) i.val) = ((L d).reference i).val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d,
      f (input (args d)) = encCirc (singletonLayers (circuit (L d))) := by
  obtain ⟨wires, hWires, hw⟩ := NativeDynamicWireList.wireList_polytime args hCount
    (fun d => (L d).input) inputAddr hInput hi
  obtain ⟨hadamard, hHadamard, hh⟩ := NativeUnaryGateSerialization.circuit_polytime [[Instr.h 0]]
  let addr (j : Fin 2) := if j.val = 0 then inputAddr else refAddr
  have hAddr (j : Fin 2) : HasProgram (addr j) := by
    fin_cases j
    · exact hInput
    · exact hRef
  have ha (d : D) (i : Fin (count (args d))) (j : Fin 2) :
      addr j (Fin.snoc (args d) i.val) = (copyWires (L d) i j).val := by
    fin_cases j
    · exact hi d i
    · exact hr d i
  obtain ⟨copy, hCopy, hc⟩ := NativeCopySerialization.circuit_polytime args hCount
    (fun d => copyWires (L d)) addr hAddr ha
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨fun w => join (tup [hadamard (wires w), copy w]), hJoin.comp ((hHadamard.comp hWires).tup2 hCopy), ?_⟩
  intro d
  let a := NativeUnaryGateSerialization.circuit [[Instr.h 0]] (List.ofFn (L d).input)
  let b := NativeCopySerialization.circuit (copyWires (L d))
  have hRun := hj (ambient d) [singletonLayers a, singletonLayers b]
  simp only [List.map_cons, List.map_nil] at hRun
  change join (tup [hadamard (wires (input (args d))), copy (input (args d))]) = _
  rw [hw, hh, hc, hRun, copyBlock]
  have hNorm {n : ℕ} (a b : Layered n) :
      singletonLayers [singletonLayers a, singletonLayers b].flatten = singletonLayers (a ++ b) := by
    have hFlat (c : Layered n) : (singletonLayers c).flatten = c.flatten := by
      simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' c.flatten
    change ([singletonLayers a, singletonLayers b].flatten).flatten.map (fun g => [g]) = _
    rw [List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append,
      hFlat, hFlat, ← List.flatten_append]
    rfl
  rw [hNorm]
  congr 2
  simp only [a, b, NativeUnaryGateSerialization.h_family, singletonLayers, List.flatten_cons, List.flatten_nil,
    List.append_nil]

end QSampVerif.NativeEPR
