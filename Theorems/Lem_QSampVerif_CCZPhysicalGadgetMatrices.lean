import Theorems.Lem_QSampVerif_CCZPhysicalBellMatrices
import Theorems.Lem_QSampVerif_EncryptedControlledCNOTRaw
import Theorems.Lem_QSampVerif_EncryptedHadamardRawRecord

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode GardenHose PauliBinary
open scoped Matrix Kronecker Classical

theorem mulVec_tensoredIdentity {A B W R : Type*} [Fintype A] [Fintype W] [DecidableEq W]
    (M : Matrix B A ℂ) (ψ : A → W × R → ℂ) (b : B) (w : W) (r : R) :
    ((M ⊗ₖ (1 : Matrix W W ℂ)) *ᵥ (fun x : A × W => ψ x.1 (x.2,r))) (b,w) =
      (M *ᵥ (ψ · (w,r))) b := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private def endpointPreparation {U V W : Type*} [DecidableEq U]
    (readInput : V → U) (resource : V → W → ℂ) : Matrix (V × W) U ℂ :=
  Matrix.of fun x j => if readInput x.1 = j then resource x.1 x.2 else 0

private theorem endpointPreparation_apply {U V W R : Type*} [Fintype U] [DecidableEq U]
    (readInput : V → U) (resource : V → W → ℂ) (ψ : U → R → ℂ)
    (x : V × W) (r : R) :
    (endpointPreparation readInput resource *ᵥ (ψ · r)) x =
      resource x.1 x.2 * ψ (readInput x.1) r := by
  simp only [endpointPreparation, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Prepare the two measured endpoint families before their Bell CNOTs. The
remaining encrypted output packets stay in the second coordinate. -/
noncomputable def physicalBellGadgetPrepareMatrix {U W : Type*}
    [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    Matrix ((Fin n → BellRecord v) × W) U ℂ :=
  (bellPacketMatrix v n π p q ⊗ₖ (1 : Matrix W W ℂ)) * endpointPreparation readInput resource

/-- Compile preparation of the fresh endpoint resources, encoding of the measured
packets, and their literal Bell readouts. All physical readout coordinates and
both surviving output tracks remain in the output basis. -/
noncomputable def physicalBellGadgetMatrix {U W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    Matrix ((Fin n → BellRecord v) × W) U ℂ :=
  ((bellReadMatrix v n e f * bellPacketMatrix v n π p q) ⊗ₖ (1 : Matrix W W ℂ)) *
    endpointPreparation readInput resource

theorem physicalBellGadget_read_prepare {U W : Type*} [Fintype W] [DecidableEq U] [DecidableEq W]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q e f : Fin n → Pad (Positions v))
    (readInput : (Fin n → BellLabel) → U) (resource : (Fin n → BellLabel) → W → ℂ) :
    (bellReadMatrix v n e f ⊗ₖ (1 : Matrix W W ℂ)) *
        physicalBellGadgetPrepareMatrix v n π p q readInput resource =
      physicalBellGadgetMatrix v n π p q e f readInput resource := by
  rw [physicalBellGadgetPrepareMatrix, physicalBellGadgetMatrix, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem physicalBellGadgetMatrix_apply {U W Ref : Type*} [Fintype U] [Fintype W] [DecidableEq U]
    [DecidableEq W] (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (readInput : (Fin n → BellLabel) → U)
    (resource : (Fin n → BellLabel) → W → ℂ) (ψ : U → Ref → ℂ)
    (raw : Fin n → BellRecord v) (w : W) (r : Ref) :
    (physicalBellGadgetMatrix v n π p q e f readInput resource *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v n π p q e f
        (fun a (t : W × Ref) => resource a t.1 * ψ (readInput a) t.2) raw (w,r) := by
  unfold physicalBellGadgetMatrix
  rw [← Matrix.mulVec_mulVec]
  let K := bellReadMatrix v n e f * bellPacketMatrix v n π p q
  let φ (a : Fin n → BellLabel) (t : W × Ref) := resource a t.1 * ψ (readInput a) t.2
  have h : endpointPreparation readInput resource *ᵥ (ψ · r) = fun t => φ t.1 (t.2,r) :=
    funext fun t => endpointPreparation_apply readInput resource ψ t r
  rw [h]
  exact (mulVec_tensoredIdentity K φ raw w r).trans
    (bellReadMatrix_mul_bellPacketMatrix v n π p q e f φ raw (w,r))

private theorem hadamardMagicInput_factor {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (a : BellLabel) (w : Report v) (r : Ref) :
    hadamardMagicInput v π k ψ a (w,r) =
      hadamardMagicInput v π k (fun _ (_ : Unit) => 1) a (w,()) * ψ a.1 r := by
  unfold hadamardMagicInput encrypt encodeWithTraps
  by_cases hz : zeroTraps (rawZIndex π k w)
  · simp only [hz, if_true, mul_one, Finset.sum_mul, mul_assoc]
  · simp [hz]

/-- The physical Kraus matrix of the compiled homomorphic H, with the original
Bell report and the encrypted second endpoint kept in its output basis. -/
noncomputable def physicalHadamardMatrix (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k p q e f : Pad (Positions v)) :
    Matrix ((Fin 1 → BellRecord v) × Report v) Bool ℂ :=
  physicalBellGadgetMatrix v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
    (fun a => (a 0).1)
    (fun a w => hadamardMagicInput v π k (fun _ (_ : Unit) => 1) (a 0) (w,()))

theorem physicalHadamardMatrix_apply {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k p q e f : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (raw : Fin 1 → BellRecord v) (w : Report v) (r : Ref) :
    (physicalHadamardMatrix v π k p q e f *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
        (fun a => hadamardMagicInput v π k ψ (a 0)) raw (w,r) := by
  rw [physicalHadamardMatrix, physicalBellGadgetMatrix_apply]
  congr 1
  funext a t
  exact (hadamardMagicInput_factor v π k ψ (a 0) t.1 t.2).symm

/-- The incoming upper logical data labels, in the order of the first Bell layer. -/
def controlledUpperInput {N n m : ℕ} (split : Fin N ≃ Fin n ⊕ Fin n)
    (tr : Fin n ≃ Bool × Fin m) (a : Fin N → BellLabel) : BinaryWord (Fin m) :=
  (controls tr (splitLayerLabels split a).1).1

private theorem controlledBellInput_factor {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (a : Fin N → BellLabel) (w : Fin n → Report v) (r : Ref) :
    controlledBellInput split tr π k c E ψ (fun x _ => χ x) a (w,r) =
      controlledBellInput split tr π k c E (fun _ (_ : Unit) => 1) (fun x _ => χ x) a (w,()) *
        ψ (controlledUpperInput split tr a) r := by
  simp only [controlledBellInput, gadgetInputs, layerInputs, tensorTracks, encodeTracks,
    controlledUpperInput, controls, one_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Physical controlled-gate matrix with the two layers of original Bell words and
both encrypted output tracks. For CNOT, use `bundleCNOT` and `cnotLowerTrack`. -/
noncomputable def physicalControlledGadgetMatrix {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (χ : BinaryWord (Fin m) → ℂ) (p q e f : Fin N → Pad (Positions v)) :
    Matrix ((Fin N → BellRecord v) × (Fin n → Report v)) (BinaryWord (Fin m)) ℂ :=
  physicalBellGadgetMatrix v N π p q e f (controlledUpperInput split tr)
    (fun a w => controlledBellInput split tr π k c E (fun _ (_ : Unit) => 1) (fun x _ => χ x) a (w,()))

theorem physicalControlledGadgetMatrix_apply {Ref : Type*} {N n m v : ℕ}
    (split : Fin N ≃ Fin n ⊕ Fin n) (tr : Fin n ≃ Bool × Fin m)
    (π : Equiv.Perm (Positions v)) (k : Fin n → Pad (Positions v)) (c : Bool)
    (E : Matrix (BinaryWord (Fin m)) (BinaryWord (Fin m)) ℂ)
    (ψ : BinaryWord (Fin m) → Ref → ℂ) (χ : BinaryWord (Fin m) → ℂ)
    (p q e f : Fin N → Pad (Positions v))
    (raw : Fin N → BellRecord v) (w : Fin n → Report v) (r : Ref) :
    (physicalControlledGadgetMatrix split tr π k c E χ p q e f *ᵥ (ψ · r)) (raw,w) =
      attackedBellPairs v N π p q e f
        (controlledBellInput split tr π k c E ψ (fun x _ => χ x)) raw (w,r) := by
  rw [physicalControlledGadgetMatrix, physicalBellGadgetMatrix_apply]
  congr 1
  funext a t
  exact (controlledBellInput_factor split tr π k c E ψ χ a t.1 t.2).symm

end QSampVerif.CCZInjection
