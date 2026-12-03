import Theorems.Lem_QSampVerif_HNNativeBasisMeasurement

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

private theorem pairCount (shifted : Bool) : bellCount 9 shifted = 4 := by cases shifted <;> decide

def pairWire (shifted : Bool) (i : Fin 4) : Fin 9 × Fin 9 :=
  bellRows 9 shifted (Fin.cast (pairCount shifted).symm i)

private theorem pair_distinct (shifted : Bool) (i : Fin 4) : (pairWire shifted i).1 ≠ (pairWire shifted i).2 := by
  intro h
  have he := congrArg Fin.val h
  change shifted.toNat + 2 * i.val = shifted.toNat + 2 * i.val + 1 at he
  omega

theorem bellPairs_disjoint (shifted : Bool) {i j : Fin 4} (h : i ≠ j) :
    Disjoint ({(pairWire shifted i).1, (pairWire shifted i).2} : Finset (Fin 9))
      {(pairWire shifted j).1, (pairWire shifted j).2} := by
  simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
  have hFirst (i : Fin 4) : (pairWire shifted i).1.val = shifted.toNat + 2 * i.val := rfl
  have hSecond (i : Fin 4) : (pairWire shifted i).2.val = shifted.toNat + 2 * i.val + 1 := rfl
  intro k hk hj
  rcases hk with rfl | rfl <;> rcases hj with e | e
  all_goals
    have he := congrArg Fin.val e
    simp only [hFirst, hSecond] at he
    have hv := Fin.val_ne_of_ne h
    omega

/-- Clifford rotation for a Bell measurement, reporting XX on the first wire
and ZZ on the second wire. -/
def pairBellWord {m : ℕ} (a b : Fin m) (h : a ≠ b) : List (Instr m) :=
  [.cnot a b h, .h a]

noncomputable def pairBellAmplitude {m : ℕ} (a b : Fin m) (ψ : QState m) (x : Qubits m) : ℂ :=
  ∑ u : Bool, hMat (x a) u * ψ (Function.update (Function.update x a u) b (xor (x b) u))

theorem pairBellWord_run {m : ℕ} (a b : Fin m) (h : a ≠ b) (ψ : QState m) (x : Qubits m) :
    runLayer (pairBellWord a b h) ψ x = pairBellAmplitude a b ψ x := by
  simp [pairBellWord, runLayer, Instr.apply, apply1, cnotState, pairBellAmplitude, Function.update_of_ne h.symm]

private def word {m : ℕ} (L : BasisLayout m) (shifted : Bool) (i : Fin 4) : List (Instr m) :=
  pairBellWord (L.data (pairWire shifted i).1) (L.data (pairWire shifted i).2) (fun h =>
    pair_distinct shifted i (L.data.injective h))

def bellRotations {m : ℕ} (L : BasisLayout m) (shifted : Bool) : Layered m :=
  singletonLayers [((List.finRange 4).flatMap (word L shifted))]

noncomputable def rotatedBell {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m) : QState m :=
  (List.finRange 4).foldl (fun φ i => pairBellAmplitude (L.data (pairWire shifted i).1)
    (L.data (pairWire shifted i).2) φ) ψ

theorem bellRotations_run {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m) :
    runLayered (bellRotations L shifted) ψ = rotatedBell L shifted ψ := by
  rw [bellRotations, singletonLayers_run]
  unfold rotatedBell
  change runLayer ((List.finRange 4).flatMap (word L shifted)) ψ = _
  generalize List.finRange 4 = jobs
  induction jobs generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    have h : runLayer ((i :: rest).flatMap (word L shifted)) ψ =
        runLayer (rest.flatMap (word L shifted)) (runLayer (word L shifted i) ψ) := List.foldl_append ..
    have hWord : runLayer (word L shifted i) ψ = pairBellAmplitude (L.data (pairWire shifted i).1)
        (L.data (pairWire shifted i).2) ψ := funext (pairBellWord_run _ _ _ _)
    rw [h, ih, hWord]
    rfl

private theorem rotatedBell_clean {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) :
    ∀ x j, x (L.report j) = true → rotatedBell L shifted ψ x = 0 := by
  unfold rotatedBell
  generalize List.finRange 4 = jobs
  induction jobs generalizing ψ with
  | nil => exact hClean
  | cons i rest ih =>
    apply ih
    intro x j hx
    unfold pairBellAmplitude
    apply Finset.sum_eq_zero
    intro u _
    rw [hClean _ j, mul_zero]
    rw [Function.update_of_ne (L.disjoint (pairWire shifted i).2 j).symm,
      Function.update_of_ne (L.disjoint (pairWire shifted i).1 j).symm]
    exact hx

/-- The first four output slots carry XX, the next four carry ZZ, and the
ninth slot is unused. This is the verifier's original brick-wall ordering. -/
def bellRoute (shifted : Bool) (j : Fin 9) : Option (Fin 9) :=
  if h : j.val < 4 then some (pairWire shifted ⟨j.val, h⟩).1
  else if h : j.val < 8 then some (pairWire shifted ⟨j.val - 4, by omega⟩).2
  else none

private def bellGather {m : ℕ} (L : BasisLayout m) (shifted : Bool) : NativeWireGather.Layout m 9 9 where
  input := L.data
  output := L.report
  disjoint := L.disjoint
  route := bellRoute shifted

def bellCircuit {m : ℕ} (L : BasisLayout m) (shifted : Bool) : Layered m :=
  bellRotations L shifted ++ NativeWireGather.circuit (bellGather L shifted)

theorem bellCircuit_valid {m : ℕ} (L : BasisLayout m) (shifted : Bool) :
    ∀ l ∈ bellCircuit L shifted, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact singletonLayers_layerOk _ _ hl
  · exact NativeWireGather.circuit_valid _ _ hl

theorem bellCircuit_run {m : ℕ} (L : BasisLayout m) (shifted : Bool) (ψ : QState m)
    (hClean : ∀ x j, x (L.report j) = true → ψ x = 0) (x : Qubits m) :
    runLayered (bellCircuit L shifted) ψ x =
      if x ∘ L.report = fun i => ((bellRoute shifted i).map (x ∘ L.data)).getD false then
        rotatedBell L shifted ψ (Steane.replaceBits L.report x (fun _ => false))
      else 0 := by
  have hAppend (a b : Layered m) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  rw [bellCircuit, hAppend, bellRotations_run]
  exact gatherFresh_run (bellGather L shifted) _ (rotatedBell_clean L shifted ψ hClean) x

@[simp] theorem bellRoute_tail (shifted : Bool) : bellRoute shifted (8 : Fin 9) = none := by
  simp [bellRoute]

end QSampVerif.HNTest.NativeMeasurement
