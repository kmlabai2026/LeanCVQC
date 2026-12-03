import Theorems.Lem_QSampVerif_TicketHadamard
import Theorems.Lem_QSampVerif_NativeGateEncoding
import Theorems.Lem_QSampVerif_NativeWireGather

set_option autoImplicit false

namespace QSampVerif.NativeEPR

open QAlgorithms QAlgorithms.Complexity

variable {n k : ℕ}

/-- Two disjoint ordered halves of the source EPR register. -/
structure Wires (n k : ℕ) where
  input : Fin k ↪ Fin n
  reference : Fin k ↪ Fin n
  disjoint : ∀ i j, input i ≠ reference j

private def gather (L : Wires n k) : NativeWireGather.Layout n k k where
  input := L.input
  output := L.reference
  route := some
  disjoint := L.disjoint

/-- Prepare one fresh Bell pair at each ordered data/reference address. -/
def circuit (L : Wires n k) : Layered n :=
  singletonLayers [(List.ofFn L.input).map Instr.h] ++ NativeWireGather.circuit (gather L)

theorem circuit_valid (L : Wires n k) : ∀ layer ∈ circuit L, LayerOk layer := by
  intro layer h
  rcases List.mem_append.mp h with h | h
  · exact singletonLayers_layerOk _ _ h
  · exact NativeWireGather.circuit_valid _ _ h

private theorem hWire_ofFn {m : ℕ} (w : List (Fin m)) :
    nativeLayeredWord (w.map RealInstr.h) = singletonLayers [w.map Instr.h] := by
  have h : (w.map RealInstr.h).flatMap nativeGateWord = w.map Instr.h := by
    induction w with
    | nil => rfl
    | cons i is ih => simp [nativeGateWord, ih]
  simp [nativeLayeredWord, h]

/-- A computational basis amplitude function. -/
def basis (b : Qubits n) : QState n := fun x => if x = b then 1 else 0

private theorem hadamardBasis (w : List (Fin n)) (hw : w.Nodup) (b x : Qubits n)
    (hBasis : ∀ i ∈ w, b i = false) :
    runLayered (singletonLayers [w.map Instr.h]) (basis b) x =
      if ∀ j, j ∉ w → x j = b j then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.length else 0 := by
  classical
  rw [← hWire_ofFn]
  let B : Qubits n → ℝ := fun y => if y = b then 1 else 0
  have hV : basis b = fun y => (B y : ℂ) := by
    funext j
    by_cases hj : j = b
    · simp [basis, B, hj]
    · simp [basis, B, hj]
  rw [hV, runLayered_nativeLayeredWord (w.map RealInstr.h) (by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    trivial) B]
  have h := run_hadamards_basis w hw b x hBasis
  change ((RealInstr.run (w.map RealInstr.h) b x : ℝ) : ℂ) = _
  rw [h]
  split <;> simp

/-- The native preparation gives the EPR tensor on its two ordered halves
and preserves the classical basis values on all other wires. -/
theorem run_on_basis (L : Wires n k) (b x : Qubits n)
    (hIn : ∀ i, b (L.input i) = false) (hReference : ∀ i, b (L.reference i) = false) :
    runLayered (circuit L) (basis b) x =
      if (∀ i, x (L.input i) = x (L.reference i)) ∧
          (∀ j, (¬∃ i, L.input i = j) → (¬∃ i, L.reference i = j) → x j = b j)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 := by
  classical
  have hB j (hj : j ∈ List.ofFn L.input) : b j = false := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact hIn i
  rw [circuit, show ∀ (c d : Layered n), runLayered (c ++ d) (basis b) =
    runLayered d (runLayered c (basis b)) from fun _ _ => List.foldl_append ..,
    NativeWireGather.run_circuit,
    hadamardBasis _ (List.nodup_ofFn_ofInjective L.input.injective) b _ hB, List.length_ofFn]
  let z := NativeWireGather.gatherBasis (gather L) x
  have hx (a b : Bool) : xor a b = false ↔ a = b := by cases a <;> cases b <;> decide
  have hRef (i : Fin k) : z (L.reference i) = xor (x (L.reference i)) (x (L.input i)) := by
    exact NativeWireGather.gatherBasis_output (gather L) x i
  have hOut (j : Fin n) (hj : ¬∃ i, L.reference i = j) : z j = x j :=
    NativeWireGather.gatherBasis_outside (gather L) x j hj
  apply if_congr ?_ rfl (rfl : (0 : ℂ) = 0)
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j hj hr => ?_⟩
    · have hNot : L.reference i ∉ List.ofFn L.input := by
        intro he
        obtain ⟨j, he⟩ := List.mem_ofFn.mp he
        exact L.disjoint j i he
      exact ((hx _ _).mp ((hRef i).symm.trans ((h _ hNot).trans (hReference i)))).symm
    · exact (hOut j hr).symm.trans (h j (fun hm => hj (List.mem_ofFn.mp hm)))
  · rintro ⟨hEq, hZero⟩ j hj
    by_cases hr : ∃ i, L.reference i = j
    · obtain ⟨i, rfl⟩ := hr
      exact (hRef i).trans (((hx _ _).mpr (hEq i).symm).trans (hReference i).symm)
    · exact (hOut j hr).trans (hZero j (fun he => hj (List.mem_ofFn.mpr he)) hr)

theorem run_on_zero (L : Wires n k) (x : Qubits n) :
    runLayered (circuit L) (zeroState n) x =
      if (∀ i, x (L.input i) = x (L.reference i)) ∧
          (∀ j, (¬∃ i, L.input i = j) → (¬∃ i, L.reference i = j) → x j = false)
      then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k else 0 :=
  run_on_basis L (fun _ => false) x (fun _ => rfl) (fun _ => rfl)

end QSampVerif.NativeEPR
