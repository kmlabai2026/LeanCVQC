import Theorems.Lem_QSampVerif_NativeMarkedExtraction
import Theorems.Lem_QSampVerif_NativeWireGather
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix

/-- Move the reconstructed answer out of the extractor before returning
its quantum state to the original prover coordinates. The extractor
ancillas stay live after the inverse. -/
structure MarkedReentryLayout (n m : ℕ) where
  data : Fin (regularTagWidth n) ↪ Fin m
  answer : Fin 9 ↪ Fin m
  answerOff : ∀ j, answer j ∉ Set.range data

namespace MarkedReentryLayout

private def copyLayout {n m : ℕ} (L : MarkedReentryLayout n m) : NativeWireGather.Layout m 9 9 where
  input := (retainedLabelLayout n).report.trans L.data
  output := L.answer
  disjoint := fun i j h => L.answerOff j ⟨(retainedLabelLayout n).report i, h⟩
  route := some

private def clearLayout {n m : ℕ} (L : MarkedReentryLayout n m) : NativeWireGather.Layout m 9 9 where
  input := L.answer
  output := (retainedLabelLayout n).report.trans L.data
  disjoint := fun j i h => L.answerOff j ⟨(retainedLabelLayout n).report i, h.symm⟩
  route := some

def moveLabel {n m : ℕ} (L : MarkedReentryLayout n m) : Layered m :=
  NativeWireGather.circuit L.copyLayout ++ NativeWireGather.circuit L.clearLayout

theorem moveLabel_occupied {n m : ℕ} (L : MarkedReentryLayout n m) (ψ : QState m)
    (y : Qubits m) (hy : runLayered L.moveLabel ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range L.data → j ∉ Set.range L.answer → y j = x j := by
  let z := NativeWireGather.gatherBasis L.clearLayout y
  let x := NativeWireGather.gatherBasis L.copyLayout z
  rw [moveLabel,show ∀ u v : Layered m, runLayered (u++v) ψ = runLayered v (runLayered u ψ) from
    fun _ _ => List.foldl_append ..,NativeWireGather.run_circuit,NativeWireGather.run_circuit] at hy
  refine ⟨x,hy,fun j hData hAnswer => ?_⟩
  have hOff : j ∉ Set.range L.clearLayout.output := fun ⟨k,hk⟩ => hData ⟨(retainedLabelLayout n).report k,hk⟩
  exact ((NativeWireGather.gatherBasis_outside L.copyLayout z j hAnswer).trans
    (NativeWireGather.gatherBasis_outside L.clearLayout y j hOff)).symm

/-- The protected label moves out before the inverse runs. Its old wires
must be zero because they were extractor workspace. -/
def circuit {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) : Layered m :=
  L.moveLabel ++ Steane.embedCircuit L.data (inverseNativeCircuit (nativeMarkedExtraction B anchor))

private noncomputable def onSlice {n : ℕ} (v : Qubits 9) (φ : QState (regularTagWidth n)) : QState (regularTagWidth n) :=
  fun y => if y ∘ (retainedLabelLayout n).report = v then φ y else 0

private theorem copy_fiber {n m : ℕ} (L : MarkedReentryLayout n m)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (y : Qubits (regularTagWidth n)) :
    runLayered (NativeWireGather.circuit L.copyLayout) ψ
      (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) = onSlice v φ y := by
  let a := Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y
  let w := NativeWireGather.gatherBasis L.copyLayout a
  have hBit (j : Fin 9) : w (L.answer j) = xor (v j) (y ((retainedLabelLayout n).report j)) := by
    rw [show w (L.answer j) = _ from NativeWireGather.gatherBasis_output L.copyLayout a j]
    change xor (a (L.answer j)) (a (L.data ((retainedLabelLayout n).report j))) = _
    exact congrArg₂ xor
      ((Steane.replaceBits_outside _ _ _ _ (L.answerOff j)).trans (Steane.replaceBits_inside _ _ _ _))
      (Steane.replaceBits_inside _ _ _ _)
  change runLayered (NativeWireGather.circuit L.copyLayout) ψ a = _
  rw [NativeWireGather.run_circuit]
  change ψ w = _
  by_cases hEq : y ∘ (retainedLabelLayout n).report = v
  · rw [onSlice, if_pos hEq]
    rw [← hφ y]
    apply congrArg ψ
    funext j
    by_cases hj : j ∈ Set.range L.answer
    · obtain ⟨i, rfl⟩ := hj
      rw [hBit, show y ((retainedLabelLayout n).report i) = v i from congrFun hEq i, Bool.xor_self,
        Steane.replaceBits_outside _ _ _ _ (L.answerOff i), Steane.replaceBits_inside]
    · have hw : w j = a j := NativeWireGather.gatherBasis_outside L.copyLayout a j hj
      rw [hw]
      change Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y j = _
      by_cases hData : j ∈ Set.range L.data
      · obtain ⟨i, rfl⟩ := hData
        simp only [Steane.replaceBits_inside]
      · simp only [Steane.replaceBits_outside _ _ _ _ hData, Steane.replaceBits_outside _ _ _ _ hj]
  · rw [onSlice, if_neg hEq]
    apply hFresh
    by_contra hZero
    apply hEq
    funext j
    have hFalse : w (L.answer j) = false := by
      cases hb : w (L.answer j)
      · rfl
      · exact False.elim (hZero ⟨j, hb⟩)
    have hX : xor (v j) (y ((retainedLabelLayout n).report j)) = false := (hBit j).symm.trans hFalse
    cases ha : v j <;> cases hb : y ((retainedLabelLayout n).report j) <;> simp [ha, hb] at hX ⊢

private theorem clearBasis_fiber {n m : ℕ} (L : MarkedReentryLayout n m) (x : Qubits m) (v : Qubits 9)
    (y : Qubits (regularTagWidth n)) :
    let report := (retainedLabelLayout n).report
    let undo := Steane.replaceBits report y (fun i => xor (y (report i)) (v i))
    NativeWireGather.gatherBasis L.clearLayout (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) =
      Steane.replaceBits L.data (Steane.replaceBits L.answer x v) undo := by
  let E := (retainedLabelLayout n).report
  let before := Steane.replaceBits L.answer x v
  let a := Steane.replaceBits L.data before y
  let undo := Steane.replaceBits E y (fun i => xor (y (E i)) (v i))
  change NativeWireGather.gatherBasis L.clearLayout a = Steane.replaceBits L.data before undo
  funext j
  by_cases hj : j ∈ Set.range L.clearLayout.output
  · obtain ⟨i, rfl⟩ := hj
    rw [NativeWireGather.gatherBasis_output]
    change xor (a (L.data (E i))) (a (L.answer i)) = Steane.replaceBits L.data before undo (L.data (E i))
    have hAnswer : a (L.answer i) = v i :=
      (Steane.replaceBits_outside _ _ _ _ (L.answerOff i)).trans (Steane.replaceBits_inside _ _ _ _)
    simp only [a, undo, hAnswer, Steane.replaceBits_inside]
  · rw [NativeWireGather.gatherBasis_outside _ _ _ hj]
    by_cases hd : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := hd
      have hReport : i ∉ Set.range E := fun ⟨k, hk⟩ => hj ⟨k, congrArg L.data hk⟩
      simp only [a, undo, Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _ hReport]
    · simp only [a, Steane.replaceBits_outside _ _ _ _ hd]

/-- Within the answer fiber, moving the label resets the old report before
projecting the chart onto the copied answer. -/
theorem moveLabel_fiber {n m : ℕ} (L : MarkedReentryLayout n m)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (y : Qubits (regularTagWidth n)) :
    runLayered L.moveLabel ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) =
      if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0 := by
  rw [moveLabel, show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_circuit, L.clearBasis_fiber]
  let E := (retainedLabelLayout n).report
  let undo := Steane.replaceBits E y (fun i => xor (y (E i)) (v i))
  rw [L.copy_fiber ψ hFresh x φ hφ v undo]
  have hRun : undo ∘ E = v ↔ y ∘ E = fun _ => false := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change Steane.replaceBits E y (fun j => xor (y (E j)) (v j)) (E i) = v i at hi
      rw [Steane.replaceBits_inside] at hi
      change y (E i) = false
      cases hy : y (E i) <;> cases hv : v i <;> simp [hy, hv] at hi ⊢
    · intro h
      funext i
      change Steane.replaceBits E y (fun j => xor (y (E j)) (v j)) (E i) = v i
      rw [Steane.replaceBits_inside, show y (E i) = false from congrFun h i, Bool.false_xor]
  change (if undo ∘ E = v then φ undo else 0) = if y ∘ E = (fun _ => false) then _ else 0
  by_cases hClear : y ∘ E = (fun _ => false)
  · rw [if_pos (hRun.mpr hClear), if_pos hClear]
    have hRead : (fun i => xor (y (E i)) (v i)) = v := by
      funext i
      rw [show y (E i) = false from congrFun hClear i, Bool.false_xor]
    exact congrArg (fun z => φ (Steane.replaceBits E y z)) hRead
  · rw [if_neg (fun h => hClear (hRun.mp h)), if_neg hClear]

/-- On the protected reconstructed-answer fiber the reentry circuit runs
the inverse on the projected chart with the report register cleared. -/
theorem circuit_fiber {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (z : Qubits (regularTagWidth n)) :
    runLayered (L.circuit B anchor) ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0) z := by
  let a := Steane.replaceBits L.data (Steane.replaceBits L.answer x v) z
  rw [circuit, show ∀ c d : Layered m, runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  have hRead : a ∘ L.data = z := funext (Steane.replaceBits_inside _ _ _)
  have hFiber : (fun y => runLayered L.moveLabel ψ (Steane.replaceBits L.data a y)) =
      (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0) := by
    funext y
    have hReplace : Steane.replaceBits L.data a y = Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y := by
      funext j
      by_cases hj : j ∈ Set.range L.data
      · obtain ⟨i, rfl⟩ := hj
        simp only [Steane.replaceBits_inside]
      · simp only [a, Steane.replaceBits_outside _ _ _ _ hj]
    rw [hReplace]
    exact L.moveLabel_fiber ψ hFresh x φ hφ v y
  change runLayered _ (fun y => runLayered L.moveLabel ψ (Steane.replaceBits L.data a y))
    (a ∘ L.data) = _
  rw [hRead, hFiber]

theorem circuit_valid {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    ∀ l ∈ L.circuit B anchor, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · rcases List.mem_append.mp h with h | h
    · exact NativeWireGather.circuit_valid _ _ h
    · exact NativeWireGather.circuit_valid _ _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (inverseNativeCircuit_layerOk _) l h

theorem circuit_size_le {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    numInstr (L.circuit B anchor) ≤ 18 + 7 * numInstr (nativeMarkedExtraction B anchor) := by
  have hAppend (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [circuit, moveLabel, hAppend, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _))
    (inverseNativeCircuit_numInstr_le _)

end MarkedReentryLayout

/-- The inactive real continuation can return to the original wires with
exactly the original post-first-answer amplitude and blank extractor ancillas. -/
theorem run_nativeMarkedExtraction_reentry_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState n) :
    runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
      (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) =
      Steane.onRegister (regularTagInputWire n) ψ := by
  rw [← nativeMarkedExtraction_apply, inverseNativeCircuit_run]


end QSampVerif.HNTest.NativeLabel
