import Theorems.Lem_QSampVerif_ProtocolPreparationResourceMarginal
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput
import Theorems.Lem_QSampVerif_GadgetNativeResourceChart

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

theorem logicalSeed_zero (order : Bool) (x : Qubits 1) :
    runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) x = (Pi.single false 1 : Bool → ℂ) (x 0) := by
  change zeroState 1 x = _
  rw [← wireProduct_zeroState]
  simp [wireProduct]

theorem logicalSeed_plus (order : Bool) (x : Qubits 1) :
    runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) x = equatorialState 0 (x 0) := by
  change runLayer (([0] : List (Fin 1)).map Instr.h) (zeroState 1) x = _
  rw [runLayer_hadamardPlus _ (by simp)]
  simp [wireProduct]

theorem logicalSeed_epr (x : Qubits 2) :
    runLayer ([Instr.h 0,Instr.cnot 0 1 (by decide)] : List (Instr 2)) (zeroState 2) x = Distillation.epr (x 0) (x 1) := by
  change cnotState 0 1 (by decide) (runLayer (([0] : List (Fin 2)).map Instr.h) (zeroState 2)) x = _
  rw [runLayer_hadamardPlus _ (by simp)]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [cnotState,wireProduct,Fin.prod_univ_two,List.mem_singleton,if_neg h10,Function.update_self,
    Function.update_of_ne h01,Distillation.epr]
  cases x 0 <;> cases x 1 <;> simp [equatorialState]

theorem logicalSeed_hadamard (order : Bool) (x : Qubits 2) :
    runLayer (PreparationTreeKind.hadamard.logicalWord order) (zeroState 2) x = Distillation.hadamardPair (x 0) (x 1) := by
  change (Instr.h (1 : Fin 2)).apply (runLayer [Instr.h 0,Instr.cnot 0 1 (by decide)] (zeroState 2)) x = _
  rw [funext logicalSeed_epr,Distillation.hadamardPair_eq_h_epr]

private theorem nativeCCZPhaseInput (x : Qubits 3) :
    runLayer ([Instr.h 0,Instr.h 1,Instr.h 2] : List (Instr 3)) (zeroState 3) x = ((Real.sqrt 2 : ℂ)⁻¹)^3 := by
  change runLayer (([0,1,2] : List (Fin 3)).map Instr.h) (zeroState 3) x = _
  have hDistinct : ([0,1,2] : List (Fin 3)).Nodup := by decide
  have hMem (i : Fin 3) : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
  rw [runLayer_hadamardPlus _ hDistinct]
  have hPlus (b : Bool) : equatorialState 0 b = (Real.sqrt 2 : ℂ)⁻¹ := by cases b <;> simp [equatorialState]
  simp [wireProduct,hMem,hPlus]

private theorem logicalSeed_phaseCCZ (x : Qubits 3) :
    runLayer (([Instr.h 0,Instr.h 1,Instr.h 2] : List (Instr 3)) ++ nativeCCZWord 0 1 2 (by decide) (by decide) (by decide))
      (zeroState 3) x = (TriorthogonalCCZ.phaseResourceColumn x : ℂ) := by
  rw [show runLayer (_ ++ _) _ = runLayer (nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide))
    (runLayer [Instr.h 0,Instr.h 1,Instr.h 2] (zeroState 3)) from List.foldl_append ..,run_nativeCCZWord,nativeCCZPhaseInput]
  unfold TriorthogonalCCZ.phaseResourceColumn RealInstr.apply
  by_cases h : (x 0 && x 1 && x 2) = true <;> simp [h]

/-- The complete logical CCZ leaf word includes the third-wire Hadamard
that makes its output exactly the Section 10 injection state. -/
theorem logicalSeed_ccz (order : Bool) (x : Qubits 3) :
    runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) x = (CCZInjection.magicState (x 0,x 1,x 2) : ℂ) := by
  change runLayer (([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide)) ++
    [Instr.h 2]) (zeroState 3) x = _
  rw [show runLayer (_ ++ [Instr.h 2]) (zeroState 3) = (Instr.h 2).apply (runLayer
    ([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide))
      (zeroState 3)) from List.foldl_append ..,funext logicalSeed_phaseCCZ]
  have hGate : hMat = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hMat,QAlgorithms.hadamard,Complex.ofReal_inv]
  rw [Instr.apply,hGate]
  exact TriorthogonalCCZ.phaseResourceColumn_finalH x

theorem terminalResourceState_ccz (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.ccz.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.ccz.resourceRows v)) :
    PreparationTreeKind.ccz.terminalResourceState v order π keys x =
      TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) (PreparationTreeKind.ccz.terminalRegisterPads v keys)
        (PreparationTreeKind.ccz.resourceReportEquiv v x) := by
  let pads : RegisterKeys v 3 := PreparationTreeKind.ccz.terminalRegisterPads v keys
  let report : RegisterBasis v 3 := PreparationTreeKind.ccz.resourceReportEquiv v x
  change encodeRegister v 3 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) b) report () =
    TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) pads report
  unfold TriorthogonalCCZ.authenticatedMagicColumn
  have hSeed : (fun (b : Qubits 3) (_ : Unit) => runLayer (PreparationTreeKind.ccz.logicalWord order) (zeroState 3) b) =
      (fun (b : Qubits 3) (_ : Unit) => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)) :=
    funext fun b => funext fun _ => logicalSeed_ccz order b
  exact congrArg (fun φ : Qubits 3 → Unit → ℂ => encodeRegister v 3 (reportPerm v π) pads φ report ()) hSeed

end

end QSampVerif.PreparationTreeKind
