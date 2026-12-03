import Theorems.Lem_QSampVerif_NativeSourceChartPlacement
import Theorems.Lem_QSampVerif_HNNativeIdealTwirlKraus

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag

private theorem retainedTwirlDataPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (j : Fin 9) :
    retainedChartPlacement e (retainedDataWire k j) = retainedDataWire d j :=
  retainedChartPlacement_selector e _

private theorem retainedTwirlFlagPlacement {k d : ℕ} (e : Fin k ↪ Fin d) :
    retainedChartPlacement e (retainedFlagWire k) = retainedFlagWire d :=
  retainedChartPlacement_selector e 0

/-- Each native source Pauli acts on the same physical data and flag
coordinates under inclusion of arbitrary stored quantum history. -/
theorem nativeSourceTwirlWord_chartPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (i : Fin 19) :
    Steane.embedCircuit (retainedChartPlacement e) (nativeSourceTwirlWord k i) =
      nativeSourceTwirlWord d i := by
  by_cases hi : i.val < 18
  · simp only [nativeSourceTwirlWord,dif_pos hi]
    split
    · change [[Instr.x (retainedChartPlacement e (retainedDataWire k _))]] = _
      rw [retainedTwirlDataPlacement]
      rfl
    · change [[Instr.s (retainedChartPlacement e (retainedDataWire k _))],[Instr.s (retainedChartPlacement e (retainedDataWire k _))]] = _
      rw [retainedTwirlDataPlacement]
      rfl
  · simp only [nativeSourceTwirlWord,dif_neg hi]
    let x := retainedDataWire k 0
    let y := retainedFlagWire k
    let u := retainedDataWire d 0
    let v := retainedFlagWire d
    change [[Instr.s (retainedChartPlacement e x)],[Instr.s (retainedChartPlacement e x)],[Instr.s (retainedChartPlacement e x)],
      [Instr.x (retainedChartPlacement e x)],[Instr.s (retainedChartPlacement e x)],
      [Instr.s (retainedChartPlacement e y)],[Instr.s (retainedChartPlacement e y)]] =
      [[Instr.s u],[Instr.s u],[Instr.s u],[Instr.x u],[Instr.s u],[Instr.s v],[Instr.s v]]
    simp only [x,y,u,v,retainedTwirlDataPlacement,retainedTwirlFlagPlacement]

private theorem embedTwirlWord_append {k d : ℕ} (e : Fin k ↪ Fin d) (a b : Layered k) :
    Steane.embedCircuit e (a++b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b := List.map_append

theorem nativeTwirlPrefixWord_chartPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (T : ℕ) (c : Qubits T) :
    Steane.embedCircuit (retainedChartPlacement e) (nativeTwirlPrefixWord k T c) =
      nativeTwirlPrefixWord d T c := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [nativeTwirlPrefixWord_succ,embedTwirlWord_append,ih]
    split
    · split
      · rw [nativeSourceTwirlWord_chartPlacement]
      · rfl
    · rfl

/-- The concrete ideal reference choice and its deferred flag phase act
on the original local native chart independently of the prior history. -/
theorem nativeIdealTwirlWord_chartPlacement {k d : ℕ} (e : Fin k ↪ Fin d) (c : IdealTwirlCoins) :
    Steane.embedCircuit (retainedChartPlacement e) (nativeIdealTwirlWord k c) = nativeIdealTwirlWord d c := by
  simp only [nativeIdealTwirlWord,embedTwirlWord_append,nativeTwirlPrefixWord_chartPlacement]
  split
  · change _ ++ [[Instr.s (retainedChartPlacement e (retainedFlagWire k))],[Instr.s (retainedChartPlacement e (retainedFlagWire k))]] =
      _ ++ [[Instr.s (retainedFlagWire d)],[Instr.s (retainedFlagWire d)]]
    rw [retainedTwirlFlagPlacement]
  · rfl

theorem nativeTwirlOuterWord_chartPlacement {k d : ℕ} (e : Fin k ↪ Fin d)
    (i : Fin 19) (b : Bool) (c : Qubits i.val) :
    Steane.embedCircuit (retainedChartPlacement e) (nativeTwirlOuterWord k i b c) = nativeTwirlOuterWord d i b c := by
  simp only [nativeTwirlOuterWord,embedTwirlWord_append,nativeTwirlPrefixWord_chartPlacement]
  split
  · rw [nativeSourceTwirlWord_chartPlacement]
  · rfl

end QSampVerif.HNTest.NativeLabel
