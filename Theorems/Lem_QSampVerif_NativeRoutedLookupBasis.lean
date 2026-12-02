import Theorems.Lem_QSampVerif_NativeRoutedLookup

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The raw amplitude vector for a computational-basis assignment. -/
noncomputable def basisAmplitudes {n : ℕ} (x : Qubits n) : QState n := fun y => if y = x then 1 else 0

namespace NativeRoutedLookup

variable {m inputs outputs bits : ℕ}

/-- The basis permutation of a routed lookup. The output is updated by XOR
so the same permutation also acts on the argument of the amplitude function. -/
noncomputable def toggle (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : Qubits m :=
  Steane.replaceBits (dataWire L) x (fun i => xor (x (dataWire L i)) (f i (record L x i)))

theorem toggle_inside (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (i : Fin outputs) :
    toggle L f x (dataWire L i) = xor (x (dataWire L i)) (f i (record L x i)) :=
  Steane.replaceBits_inside _ _ _ i

theorem toggle_outside (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (j : Fin m) (hj : ¬∃ i, dataWire L i = j) :
    toggle L f x j = x j :=
  Steane.replaceBits_outside _ _ _ _ hj

private theorem dataWire_prefix (L : Layout m inputs outputs bits)
    (j : Fin (NativeProgramInterpreter.width outputs outputs bits)) (h : outputs ≤ j.val) :
    ¬∃ i, dataWire L i = L.lookup j := by
  rintro ⟨i, he⟩
  have hEq := congrArg Fin.val (L.lookup.injective he)
  change i.val = j.val at hEq
  exact Nat.not_lt_of_ge h (hEq ▸ i.isLt)

private theorem toggle_record (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (i : Fin outputs) : record L (toggle L f x) i = record L x i := by
  funext j
  have hRec := dataWire_prefix L (NativeProgramInterpreter.recordWire outputs outputs bits i j)
    (by change outputs ≤ outputs + i.val * bits + j.val; omega)
  have hSource : toggle L f x ∘ L.gather.input = x ∘ L.gather.input := by
    funext k
    exact toggle_outside L f x _ (fun ⟨s, hs⟩ => L.input_ne_data k s hs.symm)
  simp only [record, toggle_outside L f x _ hRec, NativeWireGather.gathered, hSource]

theorem toggle_dirty (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : dirty L (toggle L f x) ↔ dirty L x := by
  have hz := dataWire_prefix L (NativeProgramInterpreter.zeroWire outputs outputs bits)
    (by change outputs ≤ outputs + outputs * bits + bits + 3; omega)
  have ht := dataWire_prefix L (NativeProgramInterpreter.selectionWire outputs outputs bits)
    (by change outputs ≤ outputs + outputs * bits; omega)
  have hc (j : Fin (bits + 2)) := dataWire_prefix L (NativeProgramInterpreter.carryWire outputs outputs bits j)
    (by change outputs ≤ outputs + outputs * bits + 1 + j.val; omega)
  have hCarry (j : Fin (bits + 2)) := toggle_outside L f x _ (hc j)
  simp only [dirty, NativeProgramInterpreter.dirty, Function.comp_apply, toggle_outside L f x _ hz,
    toggle_outside L f x _ ht, hCarry]

theorem toggle_involution (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) : toggle L f (toggle L f x) = x := by
  funext j
  by_cases hj : ∃ i, dataWire L i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [toggle_inside, toggle_inside, toggle_record]
    cases x (dataWire L i) <;> cases f i (record L x i) <;> rfl
  · rw [toggle_outside L f _ j hj, toggle_outside L f _ j hj]

/-- A clean basis input is carried to exactly one updated basis assignment. -/
theorem run_basis (L : Layout m inputs outputs bits) (f : Fin outputs → (Fin bits → Bool) → Bool)
    (x : Qubits m) (hx : ¬dirty L x) :
    runLayered (circuit L f) (basisAmplitudes x) = basisAmplitudes (toggle L f x) := by
  have hClean (y : Qubits m) (hy : dirty L y) : basisAmplitudes x y = 0 := by
    simp [basisAmplitudes, show y ≠ x from fun he => hx (he ▸ hy)]
  funext y
  by_cases hy : dirty L y
  · rw [circuit_clean L f _ hClean y hy]
    have hn : y ≠ toggle L f x := fun he => hx ((toggle_dirty L f x).mp (he ▸ hy))
    simp [basisAmplitudes, hn]
  · rw [run_circuit L f _ hClean y hy]
    change basisAmplitudes x (toggle L f y) = _
    have he : toggle L f y = x ↔ y = toggle L f x := by
      constructor
      · intro h
        rw [← h, toggle_involution]
      · intro h
        rw [h, toggle_involution]
    simp [basisAmplitudes, he]

end NativeRoutedLookup

namespace NativeWireGather

theorem run_basis {m inputs outputs : ℕ} (L : Layout m inputs outputs) (x : Qubits m) :
    runLayered (circuit L) (basisAmplitudes x) = basisAmplitudes (gatherBasis L x) := by
  funext y
  rw [run_circuit]
  have he : gatherBasis L y = x ↔ y = gatherBasis L x := by
    constructor
    · intro h
      rw [← h, gatherBasis_involution]
    · intro h
      rw [h, gatherBasis_involution]
  simp [basisAmplitudes, he]

end NativeWireGather

namespace Steane

private theorem instr_zero {n : ℕ} (g : Instr n) : g.apply (fun _ => 0) = fun _ => 0 := by
  cases g <;> funext x <;> simp [Instr.apply, apply1, cnotState]

private theorem runLayer_zero {n : ℕ} (l : List (Instr n)) : runLayer l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons g gs ih => simpa only [runLayer, List.foldl_cons, instr_zero] using ih

private theorem runLayered_zero {n : ℕ} (c : Layered n) : runLayered c (fun _ => 0) = fun _ => 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih => simpa only [runLayered, List.foldl_cons, runLayer_zero] using ih

/-- Lift basis-vector correctness through an arbitrary injective wire placement. -/
theorem runEmbedded_basis {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (x : Qubits m) (y : Qubits n)
    (h : runLayered c (basisAmplitudes (x ∘ e)) = basisAmplitudes y) :
    runLayered (embedCircuit e c) (basisAmplitudes x) = basisAmplitudes (replaceBits e x y) := by
  funext z
  rw [runEmbedded_apply]
  by_cases hOutside : ∀ j, (¬∃ a, e a = j) → z j = x j
  · have hFiber : (fun a => basisAmplitudes x (replaceBits e z a)) = basisAmplitudes (x ∘ e) := by
      funext a
      have he : replaceBits e z a = x ↔ a = x ∘ e := by
        constructor
        · intro ha
          funext i
          simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha (e i)
        · intro ha
          funext j
          by_cases hj : ∃ i, e i = j
          · obtain ⟨i, rfl⟩ := hj
            rw [replaceBits_inside, ha]
            rfl
          · rw [replaceBits_outside _ _ _ _ hj, hOutside _ hj]
      simp [basisAmplitudes, he]
    rw [hFiber, h]
    have he : z ∘ e = y ↔ z = replaceBits e x y := by
      constructor
      · intro ha
        funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha i
        · rw [replaceBits_outside _ _ _ _ hj, hOutside _ hj]
      · intro ha
        funext i
        simpa only [replaceBits_inside, Function.comp_apply] using congrFun ha (e i)
    simp [basisAmplitudes, he]
  · obtain ⟨j, hj⟩ := not_forall.mp hOutside
    obtain ⟨hj, hne⟩ := Classical.not_imp.mp hj
    have hFiber : (fun a => basisAmplitudes x (replaceBits e z a)) = fun _ => 0 := by
      funext a
      have ha : replaceBits e z a ≠ x := fun hEq =>
        hne ((replaceBits_outside _ _ _ _ hj).symm.trans (congrFun hEq j))
      simp [basisAmplitudes, ha]
    have hne' : z ≠ replaceBits e x y := fun he => hne ((congrFun he j).trans (replaceBits_outside _ _ _ _ hj))
    rw [hFiber, runLayered_zero]
    simp [basisAmplitudes, hne']

end Steane

end QSampVerif
