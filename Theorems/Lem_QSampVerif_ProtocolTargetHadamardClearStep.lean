import Theorems.Lem_QSampVerif_ProtocolTargetHadamardPauli
import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames
import Theorems.Lem_QSampVerif_CCZNativeShiftedTrapDecode
import Theorems.Lem_QSampVerif_NativePacketPauliSuffix
import Theorems.Lem_QSampVerif_CCZNativeAdaptiveReadController
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev HadamardWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The under-pad H preparation uses the original logical frame
correction, so its accepted surviving clear row is ready for the next
compiled instruction. -/
noncomputable def targetHadamardDecodedPlainInput {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ) :
    HadamardWord v × (RegisterBasis v n × R) → ℂ :=
  let frame := Function.update (fun _ : Fin n => (false,false)) i b
  let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
  ((1 : Matrix (HadamardWord v) (HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ targetHadamardPauliPlainInput v n π i ψ

private theorem targetHadamardFault_flip {v : ℕ} (q : HadamardWord v × HadamardWord v) :
    let g := NativeUseGroup.hadamard 0
    let e := nativeUseFaultPacket v g q false
    let f := nativeUseFaultPacket v g q true
    q.1 = bellPacketFaultWord v 1 (fun _ => e) (fun _ => f) := by
  intro g e f
  have h := congrArg Prod.fst ((nativeUseGroupFaultEquiv v g).apply_symm_apply q)
  exact h.symm

/-- A low original H Fourier label leaves either zero or the correctly
de-framed ideal H row, coherently retaining the entire reference. -/
theorem targetHadamardDecodedPlainInput_lowWeight {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ)
    (q : HadamardWord v × HadamardWord v) (y : HadamardWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b)) (hLow : nativeUseGroupLowWeight v (.hadamard 0) q) :
    let g := NativeUseGroup.hadamard 0
    let e := nativeUseFaultPacket v g q false
    let f := nativeUseFaultPacket v g q true
    let z : Pad (Positions v) := ⟨0,0⟩
    let raw := (packBellWords v 1).symm (y+q.1) 0
    let clear : RegisterBasis v n × R → ℂ := fun c =>
      encodeRegister v n (Equiv.refl _) (fun _ => z) (logicalHadamardAt i ψ) c.1 c.2
    (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q.1,c)) =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) z z z (raw.1 ∘ π,raw.2 ∘ π) b • clear else 0 := by
  intro g e f z raw clear
  let k := Function.update (fun _ : Fin n => z) i (absorbLogicalFrame (Equiv.refl _) z b.1 b.2)
  let frame := Function.update (fun _ : Fin n => (false,false)) i b
  let label (j : Fin n) : Pad (Positions v) := ⟨dataMask (frame j).1,dataMask (frame j).2⟩
  let F := packetBankPadMatrix (Equiv.refl _) label ⊗ₖ (1 : Matrix R R ℂ)
  let padded (c : RegisterBasis v n × R) :=
    encodeRegister v n (Equiv.refl _) k (logicalHadamardAt i ψ) c.1 c.2
  let valid := MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  let coef := authenticatedHadamardCoeff v (Equiv.refl _) z z z (raw.1 ∘ π,raw.2 ∘ π) b
  have hReads : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) =
      if valid then coef • padded else 0 := by
    funext c
    have h := loadedHadamard_nativeSlice_lowWeight v n π i ψ y b e f hY (hLow false) (hLow true) c.1 c.2
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = _
    rw [targetHadamardFault_flip q]
    by_cases hc : valid
    · simpa only [valid,if_pos hc,Pi.smul_apply,smul_eq_mul,coef,padded,raw,k,z,targetHadamardFault_flip q] using h
    · simpa only [valid,if_neg hc,Pi.zero_apply] using h
  have hKey : label = k := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [label,k,frame,Function.update_self]
      simp [absorbLogicalFrame,logicalPhysicalMask,z]
    · simp only [label,k,frame,Function.update_of_ne hj]
      have hz : dataMask (ι := Fin (7^v)) false = 0 := by
        funext a
        simp [dataMask]
      rw [hz]
  have hClear : Fᴴ *ᵥ padded = clear := by
    unfold F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hKey]
    exact packetBankPadMatrix_adj_tensor_decodeFrame v n (Equiv.refl _) k (logicalHadamardAt i ψ)
  change (fun c => (((1 : Matrix (HadamardWord v) (HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ
    targetHadamardPauliPlainInput v n π i ψ) (y+q.1,c)) = if valid then coef • clear else 0
  rw [nativePacket_row_tensor,hReads]
  by_cases h : valid
  · rw [if_pos h,if_pos h,Matrix.mulVec_smul,hClear]
  · rw [if_neg h,if_neg h,Matrix.mulVec_zero]

/-- A checked trap hit kills the under-pad H row as well as its
arbitrary carried ciphertext continuation. -/
theorem targetHadamardDecodedPlainInput_trapZero {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (b : BellLabel) (ψ : Qubits n → R → ℂ)
    (q : HadamardWord v × HadamardWord v) (y : HadamardWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b)) (hTrap : ¬ nativeUseGroupAvoidsTrap v π (.hadamard 0) q) :
    (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q.1,c)) = 0 := by
  let e := nativeUseFaultPacket v (.hadamard 0) q false
  let f := nativeUseFaultPacket v (.hadamard 0) q true
  have hHit : ¬ ((MeasurementBasis.x.flipSupport e).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∧
      (MeasurementBasis.z.flipSupport f).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :=
    fun h => hTrap ((nativeUseHadamard_avoidsTrap v π 0 q).mpr h)
  have hRow : (fun c => targetHadamardPauliPlainInput v n π i ψ (y+q.1,c)) = 0 := by
    funext c
    change (preparePhysicalBellRead v 1 π (loadedHadamardPreparation v n i R) *ᵥ _) (y+q.1,c) = 0
    rw [targetHadamardFault_flip q]
    exact hadamardLoaded_trap_zero v n π i ψ y b e f hY hHit c
  unfold targetHadamardDecodedPlainInput
  rw [nativePacket_row_tensor,hRow,Matrix.mulVec_zero]

theorem targetHadamardDecodedRow_mass_eq {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (i : Fin n) (b : BellLabel)
    (u : HadamardWord v × (RegisterBasis v n × R) → ℂ) (w : HadamardWord v) :
    let frame := Function.update (fun _ : Fin n => (false,false)) i b
    let F := packetBankPadMatrix (Equiv.refl (Positions v))
      (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
    nativePlainMass (fun c =>
      (((1 : Matrix (HadamardWord v) (HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ u) (w,c)) =
      nativePlainMass (fun c => u (w,c)) := by
  intro frame F
  have hF : (Fᴴ)ᴴ * Fᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    unfold F
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      packetBankPadMatrix_mul_conjTranspose,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [nativePacket_row_tensor]
  exact nativePlainMass_isometry Fᴴ hF _

/-- Summing every strict original H Bell refinement consumes at most
the incoming clear mass, even for an arbitrary physical input row.
The decoded frame preserves each individual row mass. -/
theorem targetHadamardDecodedRow_refinementMass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (u : HadamardWord v × (RegisterBasis v n × R) → ℂ) (q : HadamardWord v) :
    let read (b : BellLabel) :=
      let frame := Function.update (fun _ : Fin n => (false,false)) i b
      let F := packetBankPadMatrix (Equiv.refl (Positions v))
        (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix R R ℂ)
      ((1 : Matrix (HadamardWord v) (HadamardWord v) ℂ) ⊗ₖ Fᴴ) *ᵥ u
    (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (fun c => read b (y+q,c))) ≤ nativePlainMass u := by
  intro read
  let effect (y : HadamardWord v) := nativePlainMass (fun c => u (y+q,c))
  let decoder (y : HadamardWord v) : Option BellLabel := nativeUseDecodeWord v π (.hadamard 0) y
  have hMeasure (b : BellLabel) (y : HadamardWord v) :
      y ∈ strictBellWords v 1 π (fun _ => b) ↔ decoder y = some b := by
    let d : UseDecodedRecord := (fun _ => b,default)
    exact nativeUseGroupAcceptSet_mem_iff_decode v π d (.hadamard 0) y
  have hRow (b : BellLabel) (y : HadamardWord v) :
      nativePlainMass (fun c => read b (y+q,c)) = effect y :=
    targetHadamardDecodedRow_mass_eq v n i b u (y+q)
  simp only [hRow]
  change (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) ≤ _
  have hSum (b : BellLabel) : (∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) =
      ∑ y : HadamardWord v, if decoder y = some b then effect y else 0 := by
    have hs : strictBellWords v 1 π (fun _ => b) =
        Finset.univ.filter (fun y => decoder y = some b) := by
      ext y
      simpa using hMeasure b y
    rw [hs,Finset.sum_filter]
  rw [show (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b), effect y) =
      ∑ y : HadamardWord v, ∑ b : BellLabel, if decoder y = some b then effect y else 0 by
    simp only [hSum]; exact Finset.sum_comm]
  have hEach (y : HadamardWord v) :
      (∑ b : BellLabel, if decoder y = some b then effect y else 0) ≤ effect y := by
    cases h : decoder y with
    | none => simp only [reduceCtorEq,if_false,Finset.sum_const_zero]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    | some b => simp
  refine (Finset.sum_le_sum fun y _ => hEach y).trans ?_
  unfold effect nativePlainMass
  rw [show (∑ y : HadamardWord v, ∑ c, ‖u (y+q,c)‖^2) = ∑ y : HadamardWord v, ∑ c, ‖u (y,c)‖^2 from
    Equiv.sum_comp (Equiv.addRight q) (fun y => ∑ c, ‖u (y,c)‖^2)]
  exact le_of_eq (Fintype.sum_prod_type (fun x => ‖u x‖^2)).symm

/-- The strict Hadamard family consumes at most the incoming clear
mass on the original encoded input and fresh Bell resource. -/
theorem targetHadamardDecodedPlainInput_refinementMass_le {R : Type*} [Fintype R] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (ψ : Qubits n → R → ℂ) (q : HadamardWord v) :
    (∑ b : BellLabel, ∑ y ∈ strictBellWords v 1 π (fun _ => b),
      nativePlainMass (fun c => targetHadamardDecodedPlainInput v n π i b ψ (y+q,c))) ≤
      nativePlainMass (targetHadamardPauliPlainInput v n π i ψ) :=
  targetHadamardDecodedRow_refinementMass_le v n π i (targetHadamardPauliPlainInput v n π i ψ) q

end QSampVerif
