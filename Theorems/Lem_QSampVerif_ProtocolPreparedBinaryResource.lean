import Theorems.Lem_QSampVerif_ProtocolFourPlainResource
import Theorems.Lem_QSampVerif_ProtocolPreparationBasicSeeds
import Theorems.Lem_QSampVerif_NativeDistilledPacketKeys
import Theorems.Lem_QSampVerif_ProtocolDistillationTreePrograms

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7800

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation PauliBinary MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- Split a flattened binary mask into its original authenticated
logical block rows. -/
def binaryResourcePads (kind : PreparationTreeKind) (v : ℕ)
    (pads : Word (kind.resourceRows v) × Word (kind.resourceRows v)) : RegisterKeys v kind.logicalWires :=
  fun j => ⟨fun p => pads.1 (kind.flattenedResource v (j,p)),fun p => pads.2 (kind.flattenedResource v (j,p))⟩

theorem binaryResourcePads_replayed (kind : PreparationTreeKind) (v : ℕ) (bank : List (Str × List Str))
    (first height : ℕ) :
    kind.binaryResourcePads v (distillationReplayKey (kind.distillationOrientation v) (terminalDistillationLeaves bank) first height) =
      distillationReplayPacketKey (kind.distillationOrientation v) bank first height := rfl

/-- The binary Pauli representation used by the native tree replay is
exactly the packetwise authenticated column on the prepared resource.
This applies to an original CCZ leaf and any post-Four surviving mask. -/
theorem wordPad_plainResourceColumn (kind : PreparationTreeKind) (v : ℕ) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (p : Word (kind.resourceRows v) × Word (kind.resourceRows v))
    (x : Word (kind.resourceRows v)) :
    (wordPadMatrix p *ᵥ kind.plainResourceColumn v order π) x =
      encodeRegister v kind.logicalWires (reportPerm v π) (kind.binaryResourcePads v p)
        (fun b (_ : Unit) => runLayer (kind.logicalWord order) (zeroState kind.logicalWires) b)
        (kind.resourceReportEquiv v (bitsEquiv _ x)) () := by
  let a := kind.resourceReportEquiv v (bitsEquiv _ x)
  let b := kind.resourceReportEquiv v (bitsEquiv _ (x+p.1))
  let pads := kind.binaryResourcePads v p
  have hShift (j : Fin kind.logicalWires) : a j + (pads j).x = b j := by
    funext q
    simp only [a,b,pads,binaryResourcePads,Pi.add_apply,resourceReportEquiv_bits]
  have hPhase : p.2 ⬝ᵥ (x+p.1) = ∑ j, (pads j).z ⬝ᵥ b j := by
    unfold dotProduct
    rw [← Equiv.sum_comp (kind.flattenedResource v) (fun i => p.2 i * (x+p.1) i),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro q _
    rw [show b j q = (x+p.1) (kind.flattenedResource v (j,q)) from kind.resourceReportEquiv_bits v (x+p.1) j q]
    rfl
  rw [wordPadMatrix_apply,hPhase]
  unfold plainResourceColumn encodeRegister
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change sign (∑ j, (pads j).z ⬝ᵥ b j) * ((∏ j, cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j)) * _) =
    (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) * _
  have hProd : (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) =
      ∏ j, sign ((pads j).z ⬝ᵥ b j) * cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j) := by
    apply Finset.prod_congr rfl
    intro j _
    have he : cipherBasis v (reportPerm v π) (pads j) (z j) (a j) =
      sign ((pads j).z ⬝ᵥ (a j+(pads j).x)) * cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (a j+(pads j).x) := by
      simp [cipherBasis,encrypt,rawZIndex]
    exact he.trans (by rw [hShift])
  rw [hProd,Finset.prod_mul_distrib,PauliBinary.sign_sum,mul_assoc]

/-- An original CCZ preparation with its accepted binary pad log is
already the physical keyed magic column for the native tree. -/
theorem wordPad_plainResourceColumn_ccz (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.ccz.resourceRows v) × Word (PreparationTreeKind.ccz.resourceRows v))
    (x : Word (PreparationTreeKind.ccz.resourceRows v)) :
    (wordPadMatrix p *ᵥ PreparationTreeKind.ccz.plainResourceColumn v order π) x =
      TriorthogonalCCZ.authenticatedMagicColumn (reportPerm v π) (PreparationTreeKind.ccz.binaryResourcePads v p)
        (PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ x)) := by
  rw [wordPad_plainResourceColumn]
  unfold TriorthogonalCCZ.authenticatedMagicColumn
  exact congrArg (fun φ : Qubits 3 → Unit → ℂ => encodeRegister v 3 (reportPerm v π)
    (PreparationTreeKind.ccz.binaryResourcePads v p) φ
      (PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ x)) ())
    (funext fun b => funext fun _ => logicalSeed_ccz order b)

/-- The post-Four Hadamard pair is the exact two-packet resource with
its original replayed root pads. -/
theorem wordPad_plainResourceColumn_hadamard (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.hadamard.resourceRows v) × Word (PreparationTreeKind.hadamard.resourceRows v))
    (x : Word (PreparationTreeKind.hadamard.resourceRows v)) :
    let pads : RegisterKeys v 2 := PreparationTreeKind.hadamard.binaryResourcePads v p
    let a : RegisterBasis v 2 := PreparationTreeKind.hadamard.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.hadamard.plainResourceColumn v order π) x =
      encryptedHadamardResource v (reportPerm v π) (pads 0) (pads 1) (a 0) (a 1) := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  exact (congrArg (fun f : QState 2 => indexedCipherColumn (reportPerm v π) pads f a)
    (funext (logicalSeed_hadamard order))).trans (indexedCipherColumn_pair (reportPerm v π) pads a Distillation.hadamardPair)

private theorem encodeRegister_single_seed (v : ℕ) (π : Equiv.Perm (Positions v)) (pads : RegisterKeys v 1)
    (a : RegisterBasis v 1) (f : Bool → ℂ) :
    encodeRegister v 1 π pads (fun b (_ : Unit) => f (b 0)) a () =
      encrypt π (pads 0) (encodeWithTraps v (fun b (_ : Unit) => f b)) (a 0) () := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simpa only [Equiv.funUnique,Equiv.piUnique_symm_apply,Fin.prod_univ_one,uniqueElim_const] using
    (cipherBasis_sum v π (pads 0) (a 0) f)

theorem wordPad_plainResourceColumn_zero (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.zero.resourceRows v) × Word (PreparationTreeKind.zero.resourceRows v))
    (x : Word (PreparationTreeKind.zero.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.zero.binaryResourcePads v p
    let a : RegisterBasis v 1 := PreparationTreeKind.zero.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.zero.plainResourceColumn v order π) x =
      cipherBasis v (reportPerm v π) (pads 0) false (a 0) := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  let f : Bool → ℂ := Pi.single false 1
  change encodeRegister v 1 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) a () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.zero.logicalWord order) (zeroState 1) b) =
      fun b _ => f (b 0) := funext fun b => funext fun _ => logicalSeed_zero order b
  rw [h,encodeRegister_single_seed]
  unfold cipherBasis
  congr 1

theorem wordPad_plainResourceColumn_plus (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.plus.resourceRows v) × Word (PreparationTreeKind.plus.resourceRows v))
    (x : Word (PreparationTreeKind.plus.resourceRows v)) :
    let pads : RegisterKeys v 1 := PreparationTreeKind.plus.binaryResourcePads v p
    let a : RegisterBasis v 1 := PreparationTreeKind.plus.resourceReportEquiv v (bitsEquiv _ x)
    (wordPadMatrix p *ᵥ PreparationTreeKind.plus.plainResourceColumn v order π) x =
      encrypt (reportPerm v π) (pads 0) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (a 0) () := by
  intro pads a
  rw [wordPad_plainResourceColumn]
  change encodeRegister v 1 (reportPerm v π) pads
    (fun b (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) a () = _
  have h : (fun (b : Qubits 1) (_ : Unit) => runLayer (PreparationTreeKind.plus.logicalWord order) (zeroState 1) b) =
      fun b _ => QAlgorithms.hadamard (b 0) false := by
    funext b u
    rw [logicalSeed_plus]
    cases b 0 <;> simp [equatorialState,QAlgorithms.hadamard]
  rw [h]
  exact encodeRegister_single_seed v (reportPerm v π) pads a (fun b => QAlgorithms.hadamard b false)

end

end QSampVerif.PreparationTreeKind
