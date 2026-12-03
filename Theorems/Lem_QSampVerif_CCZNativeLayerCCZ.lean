import Theorems.Lem_QSampVerif_CCZNativeLayerLogicalAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode
open scoped Classical

/-- All fourteen three-qubit data inputs, with arbitrary entanglement
across these inputs and with the caller's retained reference. -/
abbrev NativeUseLayerData := Fin 14 → Qubits 3

private abbrev B (s : Fin 11) := Qubits (nativeUseWorkingCount s)

/-- The initial six working qubits of one invocation, in their actual
global coordinate's dependent basis. -/
def nativeUseLayerInitialBits (x : NativeUseLayerLogical 0) (i : Fin 14) : Qubits 6 :=
  cast (congrArg B (nativeUseLayerStage_initial i)) (x i)

/-- The three surviving working qubits of each completed invocation. -/
def nativeUseLayerFinalBits (x : NativeUseLayerLogical (14*10)) : NativeUseLayerData :=
  fun i => cast (congrArg B (nativeUseLayerStage_terminal i)) (x i)

private def dataOf (x : Qubits 6) : Qubits 3 := ![x 3,x 4,x 5]
private noncomputable def magicOf (x : Qubits 6) : ℂ := (magicState (x 0,x 1,x 2) : ℂ)

/-- Tensor one normalized magic state per invocation into the first three
working wires, while retaining the joint data and private reference. -/
noncomputable def nativeUseLayerLoadMagic {Ref : Type*}
    (φ : NativeUseLayerData → Ref → ℂ) (x : NativeUseLayerLogical 0) (r : Ref) : ℂ :=
  φ (fun i => dataOf (nativeUseLayerInitialBits x i)) r *
    ∏ i : Fin 14, magicOf (nativeUseLayerInitialBits x i)

private def cczSign (x : Qubits 3) : ℂ := if x 0 && x 1 && x 2 then -1 else 1

/-- The tensor of the fourteen parallel exact CCZ gates on jointly
entangled data. In the computational basis every gate contributes its
own sign, leaving the reference untouched. -/
noncomputable def nativeUseLayerIdealCCZ {Ref : Type*}
    (φ : NativeUseLayerData → Ref → ℂ) (x : NativeUseLayerData) (r : Ref) : ℂ :=
  (∏ i, cczSign (x i)) * φ x r

private noncomputable def magicBasis (d : Qubits 3) (y : Qubits 6) (_ : Unit) : ℂ :=
  magicOf y * (if dataOf y = d then 1 else 0)

private theorem groupedTrajectory_cast (b : UseDecodedRecord) (φ : Qubits 6 → Unit → ℂ)
    {s t : Fin 11} (h : s = t) (z : B s) :
    nativeUseGroupedLogicalTrajectory b φ s z () =
      nativeUseGroupedLogicalTrajectory b φ t (cast (congrArg B h) z) () := by
  cases h
  rfl

private theorem sum_data_delta {Ref : Type*} (φ : NativeUseLayerData → Ref → ℂ)
    (r : Ref) (x : NativeUseLayerData) (w : Fin 14 → ℂ) :
    (∑ d : NativeUseLayerData, φ d r *
      ∏ i : Fin 14, w i * (if x i = d i then 1 else 0)) =
      φ x r * ∏ i : Fin 14, w i := by
  classical
  rw [Finset.sum_eq_single x]
  · simp
  · intro d _ hd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hd)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

private theorem loadMagic_sum (b : Fin 14 → UseDecodedRecord) {Ref : Type*}
    (φ : NativeUseLayerData → Ref → ℂ) :
    (fun (x : NativeUseLayerLogical 0) (r : Ref) => ∑ d : NativeUseLayerData, φ d r *
      ∏ i, nativeUseGroupedLogicalTrajectory (b i) (magicBasis (d i)) (nativeUseLayerStage 0 i) (x i) ()) =
      nativeUseLayerLoadMagic φ := by
  funext x r
  have hAt (i : Fin 14) (d : NativeUseLayerData) :
      nativeUseGroupedLogicalTrajectory (b i) (magicBasis (d i)) (nativeUseLayerStage 0 i) (x i) () =
        magicOf (nativeUseLayerInitialBits x i) * (if dataOf (nativeUseLayerInitialBits x i) = d i then 1 else 0) :=
    (groupedTrajectory_cast (b i) (magicBasis (d i)) (nativeUseLayerStage_initial i) (x i)).trans rfl
  simp only [hAt, nativeUseLayerLoadMagic]
  exact sum_data_delta φ r (fun i => dataOf (nativeUseLayerInitialBits x i))
    (fun i => magicOf (nativeUseLayerInitialBits x i))

private theorem magicBasis_final {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (b : UseDecodedRecord)
    (d z : Qubits 3) :
    nativeUseGroupedLogicalTrajectory b (magicBasis d) 10 z () =
      ((branchScale : ℂ) * cczSign z) * (if z = d then 1 else 0) := by
  rw [nativeUseGroupedLogicalTrajectory_final split tr π aux]
  let input (x : Qubits 3) (_ : Unit) : ℂ := if x = d then 1 else 0
  have h := congrFun (congrFun
    (nativeHonestUseProgram_logical_ccz split tr π aux b.2.2 input) z) ()
  rw [show (nativeHonestUseProgram split tr π aux b.2.2).logical (magicBasis d) z () =
      (branchScale : ℂ) * (if z 0 && z 1 && z 2 then -input z () else input z ()) from h]
  unfold cczSign input
  split <;> by_cases hEq : z = d <;> simp [hEq]

/-- The initial logical column for one data basis value and its ideal
three-wire CCZ magic state in the original six-wire order. -/
noncomputable def nativeUseMagicDataColumn (d : Qubits 3) : Qubits 6 → Unit → ℂ := magicBasis d

/-- The exact local ideal CCZ factor on each original logical column. -/
theorem nativeUseMagicDataColumn_final {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (b : UseDecodedRecord)
    (d z : Qubits 3) :
    nativeUseGroupedLogicalTrajectory b (nativeUseMagicDataColumn d) 10 z () =
      ((branchScale : ℂ) * (if z 0 && z 1 && z 2 then -1 else 1)) * (if z = d then 1 else 0) :=
  magicBasis_final split tr π aux b d z

/-- The complete logical replay of the actual fourteen-invocation layer,
with all magic states loaded, is the ideal parallel CCZ action for every
decoded refinement, with the exact intrinsic branch scale. -/
theorem nativeUseLayerLogicalTrajectory_ccz {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (b : Fin 14 → UseDecodedRecord) (φ : NativeUseLayerData → Ref → ℂ)
    (x : NativeUseLayerLogical (14*10)) (r : Ref) :
    nativeUseLayerLogicalTrajectory b (nativeUseLayerLoadMagic φ) (14*10) x r =
      (branchScale : ℂ)^14 * nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r := by
  rw [← loadMagic_sum b φ, nativeUseLayerLogicalTrajectory_sum_product b (fun d i => magicBasis (d i)) φ _ le_rfl]
  have hAt (i : Fin 14) (d : NativeUseLayerData) :
      nativeUseGroupedLogicalTrajectory (b i) (magicBasis (d i)) (nativeUseLayerStage (14*10) i) (x i) () =
        ((branchScale : ℂ) * cczSign (nativeUseLayerFinalBits x i)) *
          (if nativeUseLayerFinalBits x i = d i then 1 else 0) := by
    exact (groupedTrajectory_cast (b i) (magicBasis (d i)) (nativeUseLayerStage_terminal i) (x i)).trans
      (magicBasis_final split tr π aux (b i) (d i) (nativeUseLayerFinalBits x i))
  simp only [hAt]
  rw [sum_data_delta, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold nativeUseLayerIdealCCZ
  ring

end QSampVerif.CCZInjection
