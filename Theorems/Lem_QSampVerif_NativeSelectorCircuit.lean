import Theorems.Lem_QSampVerif_NativeFiniteInput

set_option autoImplicit false

namespace QSampVerif.NativeFiniteChoice

open QAlgorithms QAlgorithms.Complexity

private theorem selector_replacement_preserves_body {n k : ℕ} (x : Qubits (width n k)) (b : Qubits k) :
    Steane.replaceBits (selectorWire n k) x b ∘ bodyWire n k = x ∘ bodyWire n k := by
  funext i
  apply Steane.replaceBits_outside
  rintro ⟨j, h⟩
  have hVal := congrArg Fin.val h
  change j.val = k + i.val at hVal
  omega

private theorem selector_replacement_preserves_clean {n k : ℕ} (x : Qubits (width n k)) (b : Qubits k) :
    Steane.replaceBits (selectorWire n k) x b ∘ cleanWire n k = x ∘ cleanWire n k := by
  funext i
  apply Steane.replaceBits_outside
  rintro ⟨j, h⟩
  have hVal := congrArg Fin.val h
  change j.val = k + n + i.val at hVal
  omega

/-- A native gate word on the selector register acts on each amplitude
fiber with the data and all selector scratch wires held fixed. -/
theorem run_onSelector {n k : ℕ} (c : Layered k) (v : Qubits k → QState n) :
    runLayered (Steane.embedCircuit (selectorWire n k) c) (state k v) =
      state k (fun b x => runLayered c (fun b' => v b' x) b) := by
  classical
  funext x
  rw [Steane.runEmbedded_apply, state_apply]
  have hFiber (b : Qubits k) :
      state k v (Steane.replaceBits (selectorWire n k) x b) =
        if ∀ j : Fin k, x (cleanWire n k j) = false then v b (x ∘ bodyWire n k) else 0 := by
    rw [state_apply]
    have hSel : Steane.replaceBits (selectorWire n k) x b ∘ selectorWire n k = b :=
      funext (Steane.replaceBits_inside _ _ _)
    have hClean (j : Fin k) : Steane.replaceBits (selectorWire n k) x b (cleanWire n k j) =
        x (cleanWire n k j) := congrFun (selector_replacement_preserves_clean x b) j
    simp only [hSel, selector_replacement_preserves_body, hClean]
  simp only [hFiber]
  by_cases h : ∀ j : Fin k, x (cleanWire n k j) = false
  · simp only [if_pos h]
  · simp only [if_neg h, Steane.runLayered_zero]

end QSampVerif.NativeFiniteChoice
