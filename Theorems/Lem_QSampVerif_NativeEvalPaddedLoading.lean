import Theorems.Lem_QSampVerif_NativeEvalProgramLoading
import Theorems.Lem_QSampVerif_BoundedStackPaddedIO

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution NativeProgramEncoding Turing E261Clock
attribute [local instance] FinTM2.kFin FinTM2.ΛFin

variable {m n gates reports cap : ℕ}

/-- Route the value half of the classical compiler's padded output into Eval's
program registers. The classical and quantum computation banks are disjoint. -/
def Loader.fromPadded (L : Layout m n gates reports) (output : Fin (2 * cap) ↪ Fin m)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (hGate : ∀ a j, output a ≠ L.program j) (hReport : ∀ a j, output a ≠ L.readout j) :
    Loader m n gates reports where
  eval := L
  source := ((Fin.castLEEmb hCap).trans (payloadWire cap)).trans output
  sourceOffGate _ j := hGate _ j
  sourceOffReadout _ j := hReport _ j

/-- An exact padded classical result installs the original Eval circuit's gate
program and ordered quantum readout program without changing their order. -/
theorem Loader.installs_padded (L : Layout m n gates reports) (output : Fin (2 * cap) ↪ Fin m)
    (hCap : gates * NativeProgramCode.recordWidth n + reports * n ≤ cap)
    (hGate : ∀ a j, output a ≠ L.program j) (hReport : ∀ a j, output a ≠ L.readout j)
    (E : EvalCircuit) (fits : E.N ≤ n) (x : Qubits m)
    (hOutput : x ∘ output = paddedBank cap (rawEvalProgram n gates reports E fits))
    (hGateZero : ∀ i, x (gateProgramWires L i) = false)
    (hAddressZero : ∀ i, x (readoutProgramWires L i) = false) :
    let loader := Loader.fromPadded L output hCap hGate hReport
    hasGateCode L (evalWord E fits) (loader.loaded x) ∧ hasReadout L (evalRoute reports E fits) (loader.loaded x) := by
  dsimp only
  let loader := Loader.fromPadded L output hCap hGate hReport
  let w := gateProgram (evalWord E fits) gates
  let r := readoutProgram (E.outW.map (Fin.castLEEmb fits)) reports
  have hLen : w.length = gates * NativeProgramCode.recordWidth n := by
    simp only [w, gateProgram_ofFn, List.length_ofFn]
  have hSource (i : Fin (gates * NativeProgramCode.recordWidth n + reports * n)) :
      x (loader.source i) = (w ++ r).getD i.val false := by
    change (x ∘ output) (payloadWire cap (Fin.castLEEmb hCap i)) = _
    rw [hOutput, paddedBank_payload]
    rfl
  apply Loader.installs loader E fits x hGateZero hAddressZero
  · intro i
    rw [hSource]
    simp only [List.getD_eq_getElem?_getD, Fin.val_castAdd]
    rw [List.getElem?_append_left (by rw [hLen]; exact i.isLt)]
  · intro i
    rw [hSource]
    simp only [List.getD_eq_getElem?_getD, Fin.val_natAdd]
    rw [List.getElem?_append_right (by rw [hLen]; exact Nat.le_add_right _ _), hLen, Nat.add_sub_cancel_left]

theorem rawEvalProgram_length (n gates reports : ℕ) (E : EvalCircuit) (fits : E.N ≤ n) :
    (rawEvalProgram n gates reports E fits).length = gates * NativeProgramCode.recordWidth n + reports * n := by
  simp only [rawEvalProgram, List.length_append, gateProgram_ofFn, readoutProgram_ofFn, List.length_ofFn]

/-- The bounded classical execution's output capacity automatically fits both
native program banks whenever it produces the exact raw Eval payload. -/
theorem loadingCapacity_of_output {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) (w : Str) (t cap : ℕ)
    (hTime : M.time.eval w.length ≤ t) (hSpace : w.length + t * pushMax M.tm.m ≤ cap)
    (n gates reports : ℕ) (E : EvalCircuit) (fits : E.N ≤ n)
    (hOutput : f w = rawEvalProgram n gates reports E fits) :
    gates * NativeProgramCode.recordWidth n + reports * n ≤ cap := by
  rw [← rawEvalProgram_length n gates reports E fits, ← hOutput]
  exact witness_output_fits M w t cap hTime hSpace


end QSampVerif.NativeEvalProgram
