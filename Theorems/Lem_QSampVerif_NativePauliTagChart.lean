import Theorems.Lem_QSampVerif_NativeSelectorCircuit
import Theorems.Lem_QSampVerif_NativeParityReflection

set_option autoImplicit false

namespace QSampVerif.NativePauliTag

open QAlgorithms QAlgorithms.Complexity

/-- Flip one physical tag bit in a computational basis assignment. -/
def flipAt {n : ℕ} (i : Fin n) (b : Qubits n) : Qubits n :=
  Function.update b i (!(b i))

def bitFlip {n : ℕ} (i : Fin n) (v : QState n) : QState n :=
  fun b => v (flipAt i b)

noncomputable def bitPhase {n : ℕ} (i : Fin n) (v : QState n) : QState n :=
  fun b => answerSign (b i) * v b

def bitFlipWord {n : ℕ} (i : Fin n) : Layered n := [[.x i]]

def bitPhaseWord {n : ℕ} (i : Fin n) : Layered n := [[.s i], [.s i]]

theorem run_bitFlipWord {n : ℕ} (i : Fin n) (v : QState n) :
    runLayered (bitFlipWord i) v = bitFlip i v := by
  funext b
  cases h : b i <;> simp [bitFlipWord, bitFlip, flipAt, runLayered, runLayer,
    Instr.apply, apply1, xMat, h]

theorem run_bitPhaseWord {n : ℕ} (i : Fin n) (v : QState n) :
    runLayered (bitPhaseWord i) v = bitPhase i v := by
  funext b
  change (Instr.s i).apply ((Instr.s i).apply v) b = _
  rw [nativePhaseGate_run, nativePhaseGate_run]
  cases h : b i <;> simp [bitPhase, answerSign, h, ← mul_assoc]

theorem apply1_bitFlip_offWire {n : ℕ} (U : Matrix Bool Bool ℂ) (i j : Fin n) (h : i ≠ j) (v : QState n) :
    apply1 U j (bitFlip i v) = bitFlip i (apply1 U j v) := by
  funext b
  simp only [apply1, bitFlip, flipAt, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun t => U (b j) a * v t) (Function.update_comm h.symm _ _ _)

theorem apply1_bitPhase_offWire {n : ℕ} (U : Matrix Bool Bool ℂ) (i j : Fin n) (h : i ≠ j) (v : QState n) :
    apply1 U j (bitPhase i v) = bitPhase i (apply1 U j v) := by
  funext b
  simp only [apply1, bitPhase, Function.update_of_ne h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- If each native block commutes with an action on amplitudes, their
chronological concatenation does as well. -/
theorem run_flatten_commutes {n : ℕ} (words : List (Layered n)) (T : QState n → QState n)
    (h : ∀ word ∈ words, ∀ u, runLayered word (T u) = T (runLayered word u)) (u : QState n) :
    runLayered words.flatten (T u) = T (runLayered words.flatten u) := by
  induction words generalizing u with
  | nil => rfl
  | cons a l ih =>
    have hRun (c d : Layered n) (v : QState n) : runLayered (c ++ d) v = runLayered d (runLayered c v) :=
      List.foldl_append
    simp only [List.flatten_cons, hRun]
    rw [h a List.mem_cons_self, ih (fun word hw => h word (List.mem_cons_of_mem _ hw))]


/-- The first normal-form tag has one X, G and Z bit per data coordinate. -/
structure TagCoordinate (n : ℕ) where
  x : Fin n
  g : Fin n
  z : Fin n
  xg : x ≠ g
  xz : x ≠ z
  gz : g ≠ z

namespace TagCoordinate

variable {n : ℕ}

/-- Fourier transform the Z bit, then add it and the G bit into the X bit. -/
def dataChart (c : TagCoordinate n) : Layered n :=
  [[.h c.z], [.cnot c.g c.x c.xg.symm], [.cnot c.z c.x c.xz.symm]]

/-- The uncharted regular action of Z on a central-minus amplitude. -/
noncomputable def signedZ (c : TagCoordinate n) (v : QState n) : QState n :=
  fun b => answerSign (xor (b c.x) (b c.g)) * v (flipAt c.z b)

private def pullback (c : TagCoordinate n) (b : Qubits n) (z : Bool) : Qubits n :=
  Function.update (Function.update b c.x (xor (xor (b c.x) (b c.z)) (b c.g))) c.z z

private theorem dataChart_apply (c : TagCoordinate n) (v : QState n) (b : Qubits n) :
    runLayered c.dataChart v b = ∑ z : Bool, hMat (b c.z) z * v (c.pullback b z) := by
  unfold dataChart pullback
  simp only [runLayered, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState, apply1]
  simp only [Function.update_of_ne c.xg.symm, Function.update_of_ne c.xz.symm,
    Function.update_self, Function.update_idem]

private theorem pullback_flip_data (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    c.pullback (flipAt c.x b) z = flipAt c.x (c.pullback b z) := by
  have hBit (x y w : Bool) : xor (xor (!x) y) w = !(xor (xor x y) w) := by decide +revert
  unfold pullback flipAt
  rw [Function.update_self, Function.update_of_ne c.xz.symm, Function.update_of_ne c.xg.symm,
    hBit, Function.update_idem, Function.update_of_ne c.xz, Function.update_self]
  rw [Function.update_comm c.xz (xor (xor (b c.x) (b c.z)) (b c.g)) z b, Function.update_idem]
  exact Function.update_comm c.xz _ _ _

/-- The retained data qubit carries the original left X action. -/
theorem dataChart_X (c : TagCoordinate n) (v : QState n) :
    runLayered c.dataChart (bitFlip c.x v) = bitFlip c.x (runLayered c.dataChart v) := by
  funext b
  simp only [dataChart_apply, bitFlip, pullback_flip_data]
  have hz : flipAt c.x b c.z = b c.z := Function.update_of_ne c.xz.symm _ _
  simp only [hz]

private theorem pullback_z_phase (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    answerSign (xor (c.pullback b z c.x) (c.pullback b z c.g)) =
      answerSign (xor (b c.x) (b c.z)) := by
  simp only [pullback, Function.update_of_ne c.xz, Function.update_self,
    Function.update_of_ne c.gz, Function.update_of_ne c.xg.symm, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

private theorem pullback_flip_z (c : TagCoordinate n) (b : Qubits n) (z : Bool) :
    flipAt c.z (c.pullback b z) = c.pullback b (!z) := by
  simp only [flipAt, pullback, Function.update_self, Function.update_idem]

private theorem hadamard_flip_col (b z : Bool) :
    hMat b (!z) = answerSign b * hMat b z := by
  cases b <;> cases z <;> simp [hMat, answerSign]

private theorem signedHadamard_fold (a b : Bool) (u : Bool → ℂ) :
    (∑ z : Bool, hMat b z * (answerSign (xor a b) * u (!z))) =
      answerSign a * (∑ z : Bool, hMat b z * u z) := by
  rw [← Fintype.sum_equiv (Equiv.swap false true)
    (fun z => hMat b (!z) * (answerSign (xor a b) * u z))
    (fun z => hMat b z * (answerSign (xor a b) * u (!z)))]
  · simp only [hadamard_flip_col, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    cases a <;> cases b <;> simp [answerSign]
  · intro z
    cases z <;> rfl

/-- The retained data qubit carries the regular Z action as its basis sign. -/
theorem dataChart_Z (c : TagCoordinate n) (v : QState n) :
    runLayered c.dataChart (c.signedZ v) = bitPhase c.x (runLayered c.dataChart v) := by
  funext b
  simp only [dataChart_apply, signedZ, pullback_z_phase, pullback_flip_z, bitPhase]
  exact signedHadamard_fold _ _ (fun z => v (c.pullback b z))

private theorem pullback_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x) (hZ : i ≠ c.z)
    (b : Qubits n) (z : Bool) : c.pullback b z i = b i := by
  simp only [pullback, Function.update_of_ne hX, Function.update_of_ne hZ]

private theorem pullback_flip_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hG : i ≠ c.g) (hZ : i ≠ c.z) (b : Qubits n) (z : Bool) :
    c.pullback (flipAt i b) z = flipAt i (c.pullback b z) := by
  let x := xor (xor (b c.x) (b c.z)) (b c.g)
  simp only [pullback, flipAt, Function.update_of_ne hX.symm, Function.update_of_ne hG.symm,
    Function.update_of_ne hZ.symm, Function.update_of_ne hZ, Function.update_of_ne hX]
  change Function.update (Function.update (Function.update b i (!(b i))) c.x x) c.z z =
    Function.update (Function.update (Function.update b c.x x) c.z z) i (!(b i))
  rw [Function.update_comm hX (!(b i)) x b,
    Function.update_comm hZ (!(b i)) z (Function.update b c.x x)]

/-- A chart for one coordinate leaves every unrelated bit flip intact. -/
theorem dataChart_X_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hG : i ≠ c.g) (hZ : i ≠ c.z) (v : QState n) :
    runLayered c.dataChart (bitFlip i v) = bitFlip i (runLayered c.dataChart v) := by
  funext b
  simp only [dataChart_apply, bitFlip, pullback_flip_offCoordinate c i hX hG hZ]
  have hz : flipAt i b c.z = b c.z := Function.update_of_ne hZ.symm _ _
  simp only [hz]

/-- A chart leaves the phase of every outside wire intact. -/
theorem dataChart_phase_offCoordinate (c : TagCoordinate n) (i : Fin n) (hX : i ≠ c.x)
    (hZ : i ≠ c.z) (v : QState n) :
    runLayered c.dataChart (bitPhase i v) = bitPhase i (runLayered c.dataChart v) := by
  funext b
  simp only [dataChart_apply, bitPhase, pullback_offCoordinate c i hX hZ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem signedZ_eq (d : TagCoordinate n) (v : QState n) :
    d.signedZ v = bitPhase d.x (bitPhase d.g (bitFlip d.z v)) := by
  funext b
  simp only [signedZ, answerSign_xor, bitFlip, bitPhase, mul_assoc]

/-- An unrelated regular Z translation commutes with the local chart. -/
theorem dataChart_Z_offCoordinate (c d : TagCoordinate n) (v : QState n)
    (hXX : d.x ≠ c.x) (hXZ : d.x ≠ c.z) (hGX : d.g ≠ c.x) (hGZ : d.g ≠ c.z)
    (hZX : d.z ≠ c.x) (hZG : d.z ≠ c.g) (hZZ : d.z ≠ c.z) :
    runLayered c.dataChart (d.signedZ v) = d.signedZ (runLayered c.dataChart v) := by
  simp only [signedZ_eq, dataChart_phase_offCoordinate c d.x hXX hXZ,
    dataChart_phase_offCoordinate c d.g hGX hGZ, dataChart_X_offCoordinate c d.z hZX hZG hZZ]

end TagCoordinate
end QSampVerif.NativePauliTag
