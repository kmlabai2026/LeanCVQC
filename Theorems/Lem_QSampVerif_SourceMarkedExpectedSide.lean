import Theorems.Lem_QSampVerif_SourceMarkFamilyBank
import Theorems.Lem_QSampVerif_HNNativeDefectFamilies
import Theorems.Lem_QSampVerif_ProverNormalization

set_option autoImplicit false
set_option maxRecDepth 2048

namespace QSampVerif.SourceMarkNativeTicket

open QAlgorithms QAlgorithms.Complexity HNTest.NativeLabel

/-- The two experiments choose their respective sides of the coherence
pair; the empty category is handled by the independent abort flag. -/
def expectedBadSide (right : Bool) : Option SourceDefectFamily → Bool
  | none => false
  | some f => if right then !(sourceDefectPair f.2).2 else !(sourceDefectPair f.2).1

structure ExpectedSideLayout (n : ℕ) where
  selected : Fin 121 ↪ Fin n
  expectedBad : Fin n
  selectedOff : ∀ i, selected i ≠ expectedBad

private def sideIndices (right : Bool) : List (Fin 121) :=
  (List.finRange 121).filter fun i => expectedBadSide right (sourceDefectFamilyIndex.symm i)

private def armWord {n : ℕ} (L : ExpectedSideLayout n) (indices : List (Fin 121)) : List (Instr n) :=
  indices.map fun i => .cnot (L.selected i) L.expectedBad (L.selectedOff i)

private def armParity {n : ℕ} (L : ExpectedSideLayout n) (indices : List (Fin 121)) (x : Qubits n) : Bool :=
  indices.foldr (fun i acc => xor (x (L.selected i)) acc) false

private theorem armParity_update {n : ℕ} (L : ExpectedSideLayout n) (indices : List (Fin 121))
    (x : Qubits n) (b : Bool) : armParity L indices (Function.update x L.expectedBad b) = armParity L indices x := by
  induction indices with
  | nil => rfl
  | cons i tail ih =>
    change xor (Function.update x L.expectedBad b (L.selected i)) (armParity L tail (Function.update x L.expectedBad b)) =
      xor (x (L.selected i)) (armParity L tail x)
    rw [ih, Function.update_of_ne (L.selectedOff i)]

private theorem armWord_run {n : ℕ} (L : ExpectedSideLayout n) (indices : List (Fin 121))
    (ψ : QState n) (x : Qubits n) :
    runLayer (armWord L indices) ψ x =
      ψ (Function.update x L.expectedBad (xor (x L.expectedBad) (armParity L indices x))) := by
  induction indices generalizing ψ with
  | nil =>
    change ψ x = ψ (Function.update x L.expectedBad (xor (x L.expectedBad) false))
    simp
  | cons i tail ih =>
    let gate := Instr.cnot (L.selected i) L.expectedBad (L.selectedOff i)
    change runLayer (armWord L tail) (gate.apply ψ) x = _
    rw [ih]
    change ψ (Function.update (Function.update x L.expectedBad
      (xor (x L.expectedBad) (armParity L tail x))) L.expectedBad
      (xor ((Function.update x L.expectedBad (xor (x L.expectedBad) (armParity L tail x))) L.expectedBad)
        ((Function.update x L.expectedBad (xor (x L.expectedBad) (armParity L tail x))) (L.selected i)))) = _
    simp only [Function.update_self, Function.update_of_ne (L.selectedOff i), Function.update_idem, armParity, List.foldr_cons]
    rw [Bool.xor_assoc, Bool.xor_comm (tail.foldr (fun i acc => xor (x (L.selected i)) acc) false)]

/-- Copy the selected side to a fresh bit by XOR of the one-hot controls
assigned a bad side. The family bank remains untouched. -/
def expectedSideCircuit {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) : Layered n :=
  singletonLayers [armWord L (sideIndices right)]

def expectedSideBasis {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) (x : Qubits n) : Qubits n :=
  Function.update x L.expectedBad (xor (x L.expectedBad) (armParity L (sideIndices right) x))

theorem expectedSideCircuit_basis {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) (x : Qubits n) :
    runLayered (expectedSideCircuit L right) (basisAmplitudes x) = basisAmplitudes (expectedSideBasis L right x) := by
  have hFlat : runLayered [armWord L (sideIndices right)] (basisAmplitudes x) =
      runLayer (armWord L (sideIndices right)) (basisAmplitudes x) := by
    simp only [runLayered, List.foldl_cons, List.foldl_nil]
  rw [expectedSideCircuit, singletonLayers_run, hFlat]
  let flip := expectedSideBasis L right
  have hInv (y : Qubits n) : flip (flip y) = y := by
    simp only [flip, expectedSideBasis, Function.update_self, armParity_update, Function.update_idem,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self]
  funext y
  rw [armWord_run]
  have he : flip y = x ↔ y = flip x :=
    ⟨fun h => (hInv y).symm.trans (congrArg flip h), fun h => (congrArg flip h).trans (hInv x)⟩
  change (if flip y = x then (1 : ℂ) else 0) = (if y = flip x then 1 else 0)
  simp only [he]

private theorem armParity_oneHot {n : ℕ} (L : ExpectedSideLayout n) (indices : List (Fin 121))
    (hList : indices.Nodup) (x : Qubits n) (i : Fin 121)
    (hot : ∀ j, x (L.selected j) = decide (i = j)) :
    armParity L indices x = decide (i ∈ indices) := by
  induction indices with
  | nil => rfl
  | cons j tail ih =>
    change xor (x (L.selected j)) (armParity L tail x) = decide (i ∈ j :: tail)
    rw [hot, ih (List.nodup_cons.mp hList).2]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hList).1]
    · simp [h, List.mem_cons]

theorem expectedSideBasis_read {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) (x : Qubits n) (i : Fin 121)
    (hot : ∀ j, x (L.selected j) = decide (i = j)) (hClean : x L.expectedBad = false) :
    expectedSideBasis L right x L.expectedBad = expectedBadSide right (sourceDefectFamilyIndex.symm i) := by
  have hList : (sideIndices right).Nodup := (List.nodup_finRange 121).filter _
  rw [expectedSideBasis, Function.update_self, hClean, Bool.false_xor, armParity_oneHot L _ hList x i hot]
  simp [sideIndices]

theorem expectedSideBasis_off_target {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) (x : Qubits n) (j : Fin n)
    (h : j ≠ L.expectedBad) : expectedSideBasis L right x j = x j :=
  Function.update_of_ne h _ _

theorem expectedSideCircuit_numInstr_le {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) :
    numInstr (expectedSideCircuit L right) ≤ 121 := by
  rw [expectedSideCircuit, singletonLayers_numInstr]
  simp only [numInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, armWord, List.length_map]
  calc
    _ ≤ (List.finRange 121).length := List.length_filter_le ..
    _ = 121 := List.length_finRange

/-- The outputs of the simultaneous family bank are the actual controls
of the side-selection circuit. -/
def FamilyBank.expectedSideLayout {bits n : ℕ} (L : FamilyBank bits n) (target : Fin n)
    (hOff : ∀ i, flagWire bits (L.comp i) ≠ target) : ExpectedSideLayout n where
  selected :=
    { toFun := fun i => flagWire bits (L.comp i)
      inj' := by
        intro i j h
        by_contra hne
        unfold flagWire at h
        exact L.fresh j i (fun hEq => hne hEq.symm) ⟨3 * (bits + 1) + 2, by omega⟩
          (show bits < 3 * (bits + 1) + 2 by omega) ⟨3 * (bits + 1) + 2, by omega⟩ h }
  expectedBad := target
  selectedOff := hOff

theorem FamilyBank.expectedSideBasis_read {bits n : ℕ} (L : FamilyBank bits n)
    (target : Fin n) (hOff : ∀ i, flagWire bits (L.comp i) ≠ target)
    (right : Bool) (ticket : Fin (2 ^ bits)) (x : Qubits n)
    (hOneHot : ∀ j, x (flagWire bits (L.comp j)) = decide ((sourceDefectFamilyTicket (2 ^ bits) ticket).1 = j))
    (hClean : x target = false) :
    expectedSideBasis (L.expectedSideLayout target hOff) right x target =
      expectedBadSide right (sourceDefectFamilyIndex.symm (sourceDefectFamilyTicket (2 ^ bits) ticket).1) :=
  SourceMarkNativeTicket.expectedSideBasis_read _ _ _ _ hOneHot hClean

theorem expectedSideCircuit_valid {n : ℕ} (L : ExpectedSideLayout n) (right : Bool) :
    ∀ l ∈ expectedSideCircuit L right, LayerOk l :=
  singletonLayers_layerOk _

end QSampVerif.SourceMarkNativeTicket
