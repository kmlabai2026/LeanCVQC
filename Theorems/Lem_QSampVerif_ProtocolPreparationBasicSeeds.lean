import Theorems.Lem_QSampVerif_ProtocolPreparationLogicalSeeds
import Theorems.Lem_QSampVerif_GadgetIndexedEncoding

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode MBQCPadWord
open scoped Classical

noncomputable section

private theorem encodeRegister_one_seed (v : ℕ) (π : Equiv.Perm (Positions v)) (pads : RegisterKeys v 1)
    (a : RegisterBasis v 1) (f : Bool → ℂ) :
    encodeRegister v 1 π pads (fun b (_ : Unit) => f (b 0)) a () =
      encrypt π (pads 0) (encodeWithTraps v (fun b (_ : Unit) => f b)) (a 0) () := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simpa only [Equiv.funUnique,Equiv.piUnique_symm_apply,Fin.prod_univ_one,uniqueElim_const] using
    (cipherBasis_sum v π (pads 0) (a 0) f)

theorem terminalResourceState_zero (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.zero.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.zero.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.zero.terminalRegisterPads v keys
    let report : RegisterBasis v 1 := PreparationTreeKind.zero.resourceReportEquiv v x
    PreparationTreeKind.zero.terminalResourceState v order π keys x = cipherBasis v (reportPerm v π) (pads 0) false (report 0) := by
  intro pads report
  let f : Bool → ℂ := Pi.single false 1
  change encodeRegister v 1 (reportPerm v π) pads (fun b (_ : Unit) => runLayer
    (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) report () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) =
      fun b _ => f (b 0) := funext fun b => funext fun _ => logicalSeed_zero order b
  rw [h,encodeRegister_one_seed]
  unfold cipherBasis
  congr 1

theorem terminalResourceState_plus (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.plus.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.plus.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.plus.terminalRegisterPads v keys
    let report : RegisterBasis v 1 := PreparationTreeKind.plus.resourceReportEquiv v x
    PreparationTreeKind.plus.terminalResourceState v order π keys x =
      encrypt (reportPerm v π) (pads 0) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (report 0) () := by
  intro pads report
  change encodeRegister v 1 (reportPerm v π) pads (fun b (_ : Unit) => runLayer
    (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) report () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) =
      fun b _ => QAlgorithms.hadamard (b 0) false := by
    funext b u
    rw [logicalSeed_plus]
    cases b 0 <;> simp [equatorialState,QAlgorithms.hadamard]
  rw [h]
  exact encodeRegister_one_seed v (reportPerm v π) pads report (fun b => QAlgorithms.hadamard b false)

theorem terminalResourceState_hadamard (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (keys : Fin (PreparationTreeKind.hadamard.physicalWires v+2) → RealCopyWireKey) (x : Qubits (PreparationTreeKind.hadamard.resourceRows v)) :
    let pads : RegisterKeys v 2 := PreparationTreeKind.hadamard.terminalRegisterPads v keys
    let report : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v x
    PreparationTreeKind.hadamard.terminalResourceState v order π keys x =
      encryptedHadamardResource v (reportPerm v π) (pads 0) (pads 1) (report 0) (report 1) := by
  intro pads report
  exact (congrArg (fun f : QState 2 => indexedCipherColumn (reportPerm v π) pads f report)
    (funext (logicalSeed_hadamard order))).trans (indexedCipherColumn_pair (reportPerm v π) pads report Distillation.hadamardPair)

end

end QSampVerif.PreparationTreeKind
