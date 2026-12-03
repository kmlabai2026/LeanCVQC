import Theorems.Lem_QSampVerif_ProtocolPreparationResourceMarginal
import Theorems.Lem_QSampVerif_GadgetPhysicalOneFault

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation PauliBinary MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The original prepared logical word encoded with its trap
permutation, before the terminal physical Pauli mask. -/
def plainResourceColumn (kind : PreparationTreeKind) (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (x : Word (kind.resourceRows v)) : ℂ :=
  encodeRegister v kind.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
    (fun b (_ : Unit) => runLayer (kind.logicalWord order) (zeroState kind.logicalWires) b)
    (kind.resourceReportEquiv v (bitsEquiv _ x)) ()

theorem terminalRegisterPads_zero (kind : PreparationTreeKind) (v : ℕ) :
    kind.terminalRegisterPads v (fun _ => (0,0)) = fun _ => ⟨0,0⟩ := by
  funext j
  change (⟨(fun _ => 0), (fun _ => downgradePhase 0 0)⟩ : Pad (Positions v)) = ⟨0,0⟩
  rw [show downgradePhase 0 0 = 0 by decide]
  rfl

theorem plainResourceColumn_zeroPads (kind : PreparationTreeKind) (v : ℕ) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (x : Word (kind.resourceRows v)) :
    kind.plainResourceColumn v order π x =
      kind.terminalResourceState v order π (fun _ => (0,0)) (bitsEquiv _ x) := by
  unfold plainResourceColumn terminalResourceState
  rw [terminalRegisterPads_zero]

theorem resourceReportEquiv_bits (kind : PreparationTreeKind) (v : ℕ)
    (x : Word (kind.resourceRows v)) (j : Fin kind.logicalWires) (p : Positions v) :
    kind.resourceReportEquiv v (bitsEquiv _ x) j p = x (kind.flattenedResource v (j,p)) := by
  change (if decide (x (kind.flattenedResource v (j,p)) = 1) then 1 else 0) = _
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (x (kind.flattenedResource v (j,p))) with h | h <;> simp [h]

private theorem cipherBasis_shift (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (b : Bool) (a : Report v) :
    cipherBasis v π p b a = sign (p.z ⬝ᵥ (a+p.x)) * cipherBasis v π ⟨0,0⟩ b (a+p.x) := by
  simp [cipherBasis,encrypt,rawZIndex]

/-- In the original flattened wire chart, the terminal MBQC state is
exactly the plaintext resource with the verifier's two pad digits. -/
theorem terminalResourceState_wordPad (kind : PreparationTreeKind) (v : ℕ) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) (keys : Fin (kind.physicalWires v+2) → RealCopyWireKey)
    (x : Word (kind.resourceRows v)) :
    let p := (terminalFrameX keys ∘ kind.resourceEmbedding v,terminalFrameZ keys ∘ kind.resourceEmbedding v)
    kind.terminalResourceState v order π keys (bitsEquiv _ x) =
      (wordPadMatrix p *ᵥ kind.plainResourceColumn v order π) x := by
  intro p
  let a := kind.resourceReportEquiv v (bitsEquiv _ x)
  let b := kind.resourceReportEquiv v (bitsEquiv _ (x+p.1))
  let pads := kind.terminalRegisterPads v keys
  have hShift (j : Fin kind.logicalWires) : a j + (pads j).x = b j := by
    funext q
    simp only [a,b,Pi.add_apply,resourceReportEquiv_bits]
    change _ + terminalFrameX keys (kind.resourceRow v j q) =
      _ + terminalFrameX keys (kind.resourceEmbedding v (kind.flattenedResource v (j,q)))
    rw [resourceRow_flat]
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
  unfold terminalResourceState plainResourceColumn encodeRegister
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  change (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) * _ =
    sign (∑ j, (pads j).z ⬝ᵥ b j) * ((∏ j, cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j)) * _)
  have hProd : (∏ j, cipherBasis v (reportPerm v π) (pads j) (z j) (a j)) =
      ∏ j, sign ((pads j).z ⬝ᵥ b j) * cipherBasis v (reportPerm v π) ⟨0,0⟩ (z j) (b j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [cipherBasis_shift,hShift]
  rw [hProd,Finset.prod_mul_distrib,PauliBinary.sign_sum,mul_assoc]

/-- Every original plaintext resource column starts with unit mass. -/
theorem plainResourceColumn_weight (kind : PreparationTreeKind) (v : ℕ) (order : Bool)
    (π : Equiv.Perm (Fin (3*7^v))) : vectorWeight (kind.plainResourceColumn v order π) = 1 := by
  let φ := runLayer (kind.logicalWord order) (zeroState kind.logicalWires)
  let E := (bitsEquiv (kind.resourceRows v)).trans (kind.resourceReportEquiv v)
  change (∑ x, ‖encodeRegister v kind.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
      (fun b (_ : Unit) => φ b) (E x) ()‖ ^ 2) = 1
  rw [Equiv.sum_comp E (fun a => ‖encodeRegister v kind.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
    (fun b (_ : Unit) => φ b) a ()‖ ^ 2),encodeRegister_total_weight]
  exact (runLayered_preserves_born_weight [kind.logicalWord order] (zeroState kind.logicalWires)).trans (bornWeight_zeroState _)

end

end QSampVerif.PreparationTreeKind
