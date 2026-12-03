import Theorems.Lem_QSampVerif_ProtocolPreparationTrapEncoding
import Theorems.Lem_QSampVerif_MBQCTerminalPauliAction
import Theorems.Lem_QSampVerif_MBQCRealCopyResult

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary TrapCopy MBQCPadWord
open scoped Classical Matrix

noncomputable section

def physicalRows (k : PreparationTreeKind) (v : ℕ) : Fin (k.physicalWires v) ↪ Fin (k.physicalWires v+2) :=
  Fin.castLEEmb (by omega)

def spareRows (k : PreparationTreeKind) (v : ℕ) (i : Fin 2) : Fin (k.physicalWires v+2) :=
  Fin.natAdd (k.physicalWires v) i

def resourceRow (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (p : Positions v) : Fin (k.physicalWires v+2) :=
  k.physicalRows v (k.bankChart v (.inl (j,p)))

def controlRow (k : PreparationTreeKind) (v : ℕ) : Fin (k.physicalWires v+2) :=
  k.physicalRows v (Fin.last (k.resourceRows v))

def terminalRegisterPads (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) :
    RegisterKeys v k.logicalWires := fun j => ⟨terminalFrameX keys ∘ k.resourceRow v j,terminalFrameZ keys ∘ k.resourceRow v j⟩

def terminalRegisterReport (k : PreparationTreeKind) (v : ℕ) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    RegisterBasis v k.logicalWires := fun j => a ∘ k.resourceRow v j

private theorem bankReport_bitsOfZMod (k : PreparationTreeKind) (v : ℕ) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    k.bankReport v (bitsOfZMod a ∘ k.physicalRows v) = k.terminalRegisterReport v a := by
  funext j p
  change (if decide (a (k.resourceRow v j p) = 1) then 1 else 0) = a (k.resourceRow v j p)
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (a (k.resourceRow v j p)) with h | h <;> simp [h]

private theorem slotWord_flatten {n : ℕ} (slots : List (Option (Instr n))) :
    (slots.map Option.toList).flatten = slots.filterMap id := by
  induction slots with
  | nil => rfl
  | cons o os ih => cases o <;> simp [Option.toList,ih]

private def plusAmplitude : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem equatorial_zero (b : Bool) : equatorialState 0 b = plusAmplitude := by
  cases b <;> simp [equatorialState,plusAmplitude]

private theorem run_brickworkPadded_preparationSlots (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
      (MBQCRecordedCopy.plusRows (k.physicalWires v+2)) (bitsOfZMod a) =
    encodeRegister v k.logicalWires (reportPerm v π) (fun _ => ⟨0,0⟩)
      (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.terminalRegisterReport v a) () * plusAmplitude^3 := by
  let e := k.physicalRows v
  let x := bitsOfZMod a
  change runLayered (Steane.embedCircuit e _) (wireProduct (fun _ => equatorialState 0)) x = _
  rw [runEmbedded_wireProduct]
  change runLayered ((k.preparationSlots v π order).map Option.toList) (MBQCRecordedCopy.plusRows (k.physicalWires v)) (x ∘ e) * _ = _
  rw [runLayered_eq_runLayer_flatten,slotWord_flatten,k.run_preparationSlots_trapEncoding v hv,bankReport_bitsOfZMod,equatorial_zero]
  have hCard : Fintype.card {i : Fin (k.physicalWires v+2) // i ∉ Set.range e} = 2 := by
    rw [Fintype.card_subtype_compl (· ∈ Set.range e),Set.card_range_of_injective e.injective,Fintype.card_fin,Fintype.card_fin]
    omega
  simp only [equatorial_zero,Finset.prod_const,Finset.card_univ, hCard]
  rw [mul_assoc]
  congr 1
  ring

def sparePadPhase (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (w : Fin (k.physicalWires v+2) → ZMod 2) : ZMod 2 :=
  terminalFrameZ keys (k.controlRow v) * w (k.controlRow v) +
    ∑ i : Fin 2, terminalFrameZ keys (k.spareRows v i) * w (k.spareRows v i)

private theorem paddedPhase_eq (k : PreparationTreeKind) (v : ℕ) (keys : Fin (k.physicalWires v+2) → RealCopyWireKey)
    (w : Fin (k.physicalWires v+2) → ZMod 2) :
    terminalFrameZ keys ⬝ᵥ w =
      (∑ j, (k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) + k.sparePadPhase v keys w := by
  let chart := (Equiv.sumCongr (k.bankChart v) (Equiv.refl (Fin 2))).trans finSumFinEquiv
  let q (i : Fin (k.physicalWires v+2)) := terminalFrameZ keys i * w i
  change ∑ i, q i = _
  rw [← chart.sum_comp q,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique (fun i : Fin 1 => q (chart (.inl (.inr i))))]
  have hControl : chart (.inl (.inr default)) = k.controlRow v := by
    change k.physicalRows v (k.bankChart v (.inr default)) = _
    rw [bankChart_control]
    rfl
  have hResource (j : Fin k.logicalWires) (p : Positions v) : chart (.inl (.inl (j,p))) = k.resourceRow v j p := rfl
  have hSpare (i : Fin 2) : chart (.inr i) = k.spareRows v i := rfl
  simp only [hResource,hControl,hSpare,q,terminalRegisterPads,terminalRegisterReport,dotProduct,Function.comp_apply,sparePadPhase]
  ac_rfl

private theorem encodeRegister_terminalPad (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Positions v)) (ψ : QState k.logicalWires)
    (keys : Fin (k.physicalWires v+2) → RealCopyWireKey) (a : Fin (k.physicalWires v+2) → ZMod 2) :
    let w := a + terminalFrameX keys
    encodeRegister v k.logicalWires π (k.terminalRegisterPads v keys) (fun b (_ : Unit) => ψ b) (k.terminalRegisterReport v a) () =
      sign (∑ j, (k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) *
        encodeRegister v k.logicalWires π (fun _ => ⟨0,0⟩) (fun b (_ : Unit) => ψ b) (k.terminalRegisterReport v w) () := by
  intro w
  have hAdd (j : Fin k.logicalWires) : k.terminalRegisterReport v a j + (k.terminalRegisterPads v keys j).x =
      k.terminalRegisterReport v w j := rfl
  have hCipher (j : Fin k.logicalWires) (b : Bool) :
      cipherBasis v π (k.terminalRegisterPads v keys j) b (k.terminalRegisterReport v a j) =
        sign ((k.terminalRegisterPads v keys j).z ⬝ᵥ k.terminalRegisterReport v w j) *
          cipherBasis v π ⟨0,0⟩ b (k.terminalRegisterReport v w j) := by
    simp [cipherBasis,encrypt,rawZIndex,hAdd]
  have hSum (s : Finset (Fin k.logicalWires)) (f : Fin k.logicalWires → ZMod 2) : sign (∑ j ∈ s, f j) = ∏ j ∈ s, sign (f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,sign_add,ih]
  unfold encodeRegister
  rw [hSum,Finset.mul_sum]
  simp only [hCipher,Finset.prod_mul_distrib,mul_assoc]

/-- The actual real-copy output has the verifier's authentication pads
on its original resource rows. The other three rows are separable. -/
theorem fixedTarget_terminalBank (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (d : MBQCDimensions) (hRows : k.physicalWires v+2 = d.1) (B : MBQCCopyReplay)
    (a : Fin (k.physicalWires v+2) → ZMod 2) :
    let keys := fun r : Fin (k.physicalWires v+2) => B.outputKey d.2 r.val
    MBQCRecordedCopy.fixedTarget d hRows B (k.preparationSlots v π order) (bitsOfZMod a ∘ (finCongr hRows).symm) =
      encodeRegister v k.logicalWires (reportPerm v π) (k.terminalRegisterPads v keys)
        (fun b (_ : Unit) => runLayer (k.logicalWord order) (zeroState k.logicalWires) b) (k.terminalRegisterReport v a) () *
      (sign (k.sparePadPhase v keys (a + terminalFrameX keys)) * plusAmplitude^3) := by
  intro keys
  unfold MBQCRecordedCopy.fixedTarget
  have hBasis : (bitsOfZMod a ∘ (finCongr hRows).symm) ∘ Fin.cast hRows = bitsOfZMod a := by
    funext i
    change bitsOfZMod a ((finCongr hRows).symm (finCongr hRows i)) = _
    rw [Equiv.symm_apply_apply]
  rw [hBasis,terminalPauli_amplitude,run_brickworkPadded_preparationSlots k v hv,paddedPhase_eq,sign_add,
    encodeRegister_terminalPad]
  ac_rfl

end

end QSampVerif.PreparationTreeKind
