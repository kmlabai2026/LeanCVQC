import Theorems.Lem_QSampVerif_CCZUseKeyTrajectory

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode

/-- The measurements in the injection figure, in chronologically decoded
order X on c, Z on b, and Z on a. -/
def useDecodedBit (reports : Reports) (i : Fin 3) : Bool :=
  ![reports.1, reports.2.1, reports.2.2] i

/-- Primitive actions of the literal six-wire injection schedule. Wires 0–2
start as the magic state, and wires 3–5 start as the input data. -/
inductive NativeUseInstruction
  | cnot (control target : Fin 6) (distinct : control ≠ target)
  | hadamard (wire : Fin 6) (resource : Fin 4)
  | measure (wire : Fin 6) (basis : MeasurementBasis) (report : Fin 3)
  | controlledCNOT (resource : Fin 3) (control target : Fin 6) (distinct : control ≠ target) (report : Fin 3)
  | pauli (wire : Fin 6) (x z : Bool) (report : Fin 3)

/-- The chronological instructions in Section 10's injection figure after
implementing the first controlled CZ by two mandatory H gates around a
controlled CNOT. The three reads stay in the order used by the verifier. -/
def nativeUseInstructions : List NativeUseInstruction :=
  [.cnot 0 3 (by decide), .cnot 1 4 (by decide), .hadamard 5 0, .cnot 5 2 (by decide),
   .measure 5 .x 0, .hadamard 1 1, .controlledCNOT 0 0 1 (by decide) 0, .hadamard 1 2,
   .pauli 2 false true 0, .measure 4 .z 1, .controlledCNOT 1 0 2 (by decide) 1, .pauli 1 true false 1,
   .measure 3 .z 2, .controlledCNOT 2 1 2 (by decide) 2, .pauli 0 true false 2, .hadamard 2 3]

/-- Every primitive uses the same verifier key operation as the chronological
physical replay. A direct read leaves the parked key in place. -/
def NativeUseInstruction.keyDelta {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (reports : Reports) :
    NativeUseInstruction → Option (Equiv.Perm (UsePadSlot → Pad (Positions v)))
  | .cnot i j distinct => some (useCNOTKeys i j distinct)
  | .hadamard i g => some (useHKeys π i g (h g))
  | .measure _ _ _ => none
  | .controlledCNOT g i j _ q => some (useControlledCNOTKeys split tr π g i j (useDecodedBit reports q) (c g))
  | .pauli i x z q => some (usePauliKeys π i (x && useDecodedBit reports q) (z && useDecodedBit reports q))

/-- The original report order and the key update sequence agree with the
checked verifier trajectory, including the three in-place Pauli corrections. -/
theorem nativeUseInstructions_keyStages {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (h : Fin 4 → BellLabel) (c : Fin 3 → Fin 8 → BellLabel) (reports : Reports) :
    nativeUseInstructions.filterMap (NativeUseInstruction.keyDelta split tr π h c reports) =
      useKeyStages split tr π h c reports := by
  rfl

/-- The chronological logical branch retains the measured data as spectators
until each actual measurement. It runs the first correction before reading
the middle control and the second correction before reading the last. -/
noncomputable def nativeChronologicalUse {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) : ℂ :=
  let before := runLayered (beforeMeasurementCircuit ++ [[.h 5]]) (fun y =>
    ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ))
  let afterX (a b : Bool) := runLayered (xReportCircuit reports.1) (fun z =>
    before ![z 0, z 1, z 2, a, b, reports.1])
  let afterZb (a : Bool) := runLayered (middleReportCircuit reports.2.1) (afterX a reports.2.1)
  let afterZa := runLayered (lastReportCircuit reports.2.2) (afterZb reports.2.2)
  runLayered [[.h 2]] afterZa x

/-- Interleaving the actual X/Z/Z reads and the corrections has the same
subnormalized action as the selected CCZ branch. Arbitrary reference
amplitudes pass through each gate and read. -/
theorem nativeChronologicalUse_eq {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    nativeChronologicalUse reports ψ x r =
      ((branchScale * sign (x 0 && x 1 && x 2) * ψ (x 0, x 1, x 2) r : ℝ) : ℂ) := by
  have h := run_reported_injectionCircuit reports ψ x r
  unfold nativeChronologicalUse
  simp only [correctionCircuit, runLayered, List.foldl_append] at h ⊢
  exact h

private def magicWire (i : Fin 3) : Fin 6 := Fin.castLE (by decide) i

private def usePack (x : Qubits 3) (d : Bits) : Qubits 6 :=
  ![x 0, x 1, x 2, d.1, d.2.1, d.2.2]

private def useSlice (f : QState 6) (d : Bits) : QState 3 := fun x => f (usePack x d)

private theorem usePack_magic (x : Qubits 3) (d : Bits) (i : Fin 3) :
    usePack x d (magicWire i) = x i := by
  fin_cases i <;> rfl

private theorem usePack_update (x : Qubits 3) (d : Bits) (i : Fin 3) (b : Bool) :
    Function.update (usePack x d) (magicWire i) b = usePack (Function.update x i b) d := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private def liftUseGate : Instr 3 → Instr 6
  | .h i => .h (magicWire i)
  | .s i => .s (magicWire i)
  | .t i => .t (magicWire i)
  | .x i => .x (magicWire i)
  | .cnot i j h => .cnot (magicWire i) (magicWire j) (fun he => h (Fin.ext (congrArg (fun k : Fin 6 => k.val) he)))

private theorem useSlice_apply1 (U : Matrix Bool Bool ℂ) (i : Fin 3) (f : QState 6) (d : Bits) :
    useSlice (apply1 U (magicWire i) f) d = apply1 U i (useSlice f d) := by
  funext x
  unfold useSlice apply1
  simp only [usePack_magic, usePack_update]

private theorem useSlice_gate (g : Instr 3) (f : QState 6) (d : Bits) :
    useSlice ((liftUseGate g).apply f) d = g.apply (useSlice f d) := by
  cases g <;> simp only [liftUseGate, Instr.apply, useSlice_apply1]
  funext x
  simp only [useSlice, cnotState, usePack_magic, usePack_update]

private theorem useSlice_layer (l : List (Instr 3)) (f : QState 6) (d : Bits) :
    useSlice (runLayer (l.map liftUseGate) f) d = runLayer l (useSlice f d) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    change useSlice (runLayer (l.map liftUseGate) ((liftUseGate g).apply f)) d =
      runLayer l (g.apply (useSlice f d))
    rw [ih, useSlice_gate]

private def liftUseLayers (ls : Layered 3) : Layered 6 := ls.map (List.map liftUseGate)

private theorem useSlice_layers (ls : Layered 3) (f : QState 6) (d : Bits) :
    useSlice (runLayered (liftUseLayers ls) f) d = runLayered ls (useSlice f d) := by
  induction ls generalizing f with
  | nil => rfl
  | cons l ls ih =>
    change useSlice (runLayered (liftUseLayers ls) (runLayer (l.map liftUseGate) f)) d =
      runLayered ls (runLayer l (useSlice f d))
    rw [ih, useSlice_layer]

private def readUseBit (i : Fin 6) (b : Bool) (f : QState 6) : QState 6 :=
  fun s => if s i = b then f s else 0

private theorem useSlice_read (i : Fin 6) (b : Bool) (f : QState 6) (d : Bits)
    (h : ∀ x : Qubits 3, usePack x d i = b) :
    useSlice (readUseBit i b f) d = useSlice f d := by
  funext x
  simp only [useSlice, readUseBit, if_pos (h x)]

/-- A literal native six-wire instruction interpreter. It projects each
measurement at its own chronological position and leaves its wire parked. -/
noncomputable def NativeUseInstruction.apply (reports : Reports) : NativeUseInstruction → QState 6 → QState 6
  | .cnot i j h => Instr.apply (.cnot i j h)
  | .hadamard i _ => Instr.apply (.h i)
  | .measure i .x q => fun f => readUseBit i (useDecodedBit reports q) (Instr.apply (.h i) f)
  | .measure i .z q => readUseBit i (useDecodedBit reports q)
  | .controlledCNOT _ i j h q => if useDecodedBit reports q then Instr.apply (.cnot i j h) else id
  | .pauli i x z q => fun f =>
    let f := if x && useDecodedBit reports q then Instr.apply (.x i) f else f
    if z && useDecodedBit reports q then Instr.apply (.s i) (Instr.apply (.s i) f) else f

private theorem nativeUse_shape (reports : Reports) (f : QState 6) :
    nativeUseInstructions.foldl (fun g op => op.apply reports g) f =
      let before := runLayered (beforeMeasurementCircuit ++ [[.h 5]]) f
      let fx := runLayered (liftUseLayers (xReportCircuit reports.1)) (readUseBit 5 reports.1 before)
      let fy := runLayered (liftUseLayers (middleReportCircuit reports.2.1)) (readUseBit 4 reports.2.1 fx)
      let fz := runLayered (liftUseLayers (lastReportCircuit reports.2.2)) (readUseBit 3 reports.2.2 fy)
      runLayered (liftUseLayers [[.h 2]]) fz := by
  rcases reports with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [nativeUseInstructions, NativeUseInstruction.apply, useDecodedBit, beforeMeasurementCircuit,
      xReportCircuit, middleReportCircuit, lastReportCircuit, controlledCZCorrection, liftUseLayers, liftUseGate,
      runLayered, runLayer, magicWire]

/-- The exact native gate list and each actual measurement together realize
the chronological CCZ branch described above. -/
theorem nativeUseInstructions_apply {Ref : Type*} (reports : Reports) (ψ : Bits → Ref → ℝ)
    (x : Qubits 3) (r : Ref) :
    (nativeUseInstructions.foldl (fun g op => op.apply reports g) (fun y =>
      ((magicState (y 0, y 1, y 2) * ψ (y 3, y 4, y 5) r : ℝ) : ℂ)))
      (usePack x (reports.2.2,reports.2.1,reports.1)) = nativeChronologicalUse reports ψ x r := by
  rw [nativeUse_shape]
  let d : Bits := (reports.2.2,reports.2.1,reports.1)
  have h3 : ∀ y, usePack y d 3 = reports.2.2 := fun _ => rfl
  have h4 : ∀ y, usePack y d 4 = reports.2.1 := fun _ => rfl
  have h5 : ∀ y, usePack y d 5 = reports.1 := fun _ => rfl
  change useSlice (runLayered (liftUseLayers [[.h 2]]) _) d x = _
  rw [useSlice_layers, useSlice_layers, useSlice_read 3 _ _ d h3, useSlice_layers, useSlice_read 4 _ _ d h4,
    useSlice_layers, useSlice_read 5 _ _ d h5]
  rfl

end QSampVerif.CCZInjection
