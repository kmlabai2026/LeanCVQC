import Theorems.Lem_QSampVerif_MBQCCompiledPlan
import Theorems.Lem_QSampVerif_FixedSecretControlledSwap

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def brickworkGateSlotStrips (n : ℕ) : ℕ := 6*(12*(n+2)+1)

def brickworkGateSlot {n : ℕ} (g : Option (Instr n)) : List (BrickworkStripPair (n+2)) :=
  brickworkFixedStrips [g.toList] (brickworkGateSlotStrips n)

@[simp] theorem brickworkGateSlot_length {n : ℕ} (g : Option (Instr n)) :
    (brickworkGateSlot g).length = brickworkGateSlotStrips n := by
  apply brickworkFixedStrips_length
  apply (brickworkCompiledStrips_length [g.toList]).trans
  cases g <;> simp [numInstr,brickworkGateSlotStrips]

/-- An absent native gate occupies the same public geometry as an active
gate. The code is padded independently at every slot, so changing a
secret phase cannot move any following gate. -/
def brickworkFixedGateSlots {n : ℕ} (gs : List (Option (Instr n))) : List (BrickworkStripPair (n+2)) :=
  gs.flatMap brickworkGateSlot

@[simp] theorem brickworkFixedGateSlots_length {n : ℕ} (gs : List (Option (Instr n))) :
    (brickworkFixedGateSlots gs).length = gs.length * brickworkGateSlotStrips n := by
  induction gs with
  | nil => simp [brickworkFixedGateSlots]
  | cons g rest ih =>
    change (brickworkGateSlot g ++ brickworkFixedGateSlots rest).length = _
    rw [List.length_append,brickworkGateSlot_length,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem brickworkFixedGateSlots_run {n : ℕ} (gs : List (Option (Instr n))) (ψ : QState (n+2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n+2) (brickworkFixedGateSlots gs)).mulVec ψ =
      a • runLayered (brickworkPaddedCircuit (gs.map Option.toList)) ψ := by
  induction gs generalizing ψ with
  | nil => exact ⟨1,norm_one,by simp [brickworkStripPairProduct,brickworkFixedGateSlots,brickworkPaddedCircuit,Steane.embedCircuit,runLayered]⟩
  | cons g rest ih =>
    let first := runLayered (brickworkPaddedCircuit [g.toList]) ψ
    obtain ⟨a,ha,hA⟩ := brickworkFixedStrips_apply [g.toList] (brickworkGateSlotStrips n) ψ
    obtain ⟨b,hb,hB⟩ := ih first
    let hr : 2 ≤ n+2 := by omega
    have hProd : brickworkStripPairProduct hr (brickworkFixedGateSlots (g::rest)) =
        brickworkStripPairProduct hr (brickworkFixedGateSlots rest) * brickworkStripPairProduct hr (brickworkGateSlot g) := by
      change brickworkStripPairProduct hr (brickworkGateSlot g ++ brickworkFixedGateSlots rest) = _
      simp only [brickworkStripPairProduct,List.reverse_append,List.map_append,List.prod_append]
    refine ⟨a*b,by rw [norm_mul,ha,hb,mul_one],?_⟩
    have hFirst : (brickworkStripPairProduct hr (brickworkGateSlot g)).mulVec ψ = a • first := hA
    rw [hProd,← Matrix.mulVec_mulVec,hFirst,Matrix.mulVec_smul,hB,smul_smul]
    rfl

def fixedGateSlotCopyPlan {n : ℕ} (gs : List (Option (Instr n))) (color : Option Bool) : MBQCCopyPlan :=
  ⟨⟨n+2,8*(gs.length*brickworkGateSlotStrips n)+1,color⟩,brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)⟩

theorem fixedGateSlotCopyPlan_valid {n : ℕ} (gs : List (Option (Instr n))) (color : Option Bool) :
    (fixedGateSlotCopyPlan gs color).Valid := by
  intro _
  change (brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)).length = _
  simp only [brickworkMBQCAngles_length,brickworkFixedGateSlots_length]
  rfl

theorem fixedSecretSwapCopyPlan_publicGeometry {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enabled : Bool) (color : Option Bool) :
    let p := fixedGateSlotCopyPlan (fixedSecretControlledSwap control a b hca hcb hab enabled) color
    p.shape.rows = n+2 ∧ p.shape.columns = 8*(49*brickworkGateSlotStrips n)+1 := by
  simp only [fixedGateSlotCopyPlan,fixedSecretControlledSwap_length,and_self]

end QSampVerif
