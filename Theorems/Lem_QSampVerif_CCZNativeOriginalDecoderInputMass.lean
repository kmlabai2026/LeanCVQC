import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPhaseMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFaultReference
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget
import Theorems.Lem_QSampVerif_CCZNativeHadamardResourceNorm
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget
import Theorems.Lem_QSampVerif_CCZPhysicalOuterBudget
import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private abbrev ReadBank (v : ℕ) := Fin 11 → BellRecord v

private noncomputable def decoderInputMassBasis (v : ℕ) (R : Type*) :
    ReadBank v × OriginalDecoderPadReference v R ≃ RegisterBasis v 42 × ReadBank v × R where
  toFun x := let E := selectedRegister originalDecoderDataSlots (Report v)
    (E.symm (fun j => (x.1 j).1,x.2.1),fun j => ((x.1 j).2,x.2.2.1 j),x.2.2.2)
  invFun x := let E := selectedRegister originalDecoderDataSlots (Report v)
    (fun j => ((E x.1).1 j,(x.2.1 j).1),(E x.1).2,fun j => (x.2.1 j).2,x.2.2)
  left_inv x := by
    rcases x with ⟨a,q,h,r⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    rcases x with ⟨a,h,r⟩
    dsimp only
    rw [Equiv.symm_apply_apply]

private theorem clearHadamardPair_weight (v : ℕ) :
    (∑ a : BellRecord v, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2‖ ^ 2) = 1 := by
  have h (a : BellRecord v) : encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2 =
      hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ a.1 a.2 := by
    rw [encryptedHadamardResource_outputOnly]
    simp [rawZIndex]
  simp only [h]
  exact hadamardOutputResource_weight v (Equiv.refl _) ⟨0,0⟩

private noncomputable def decoderClearData {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ) :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ

private noncomputable def decoderClearFresh (v : ℕ) (x : ReadBank v) :=
  ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (x j).1 (x j).2

/-- The jointly encoded clear Bell input on the original measured and retained chart. -/
noncomputable def originalDecoderCleanBellInput {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ)
    (x : ReadBank v × OriginalDecoderPadReference v R) :=
  encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) ψ) x.1 x.2

private theorem decoderInputEncoded_entry {v : ℕ} {R : Type*}
    (ψ : Qubits 42 → R → ℂ) (x : ReadBank v × OriginalDecoderPadReference v R) :
    let z := decoderInputMassBasis v R x
    originalDecoderCleanBellInput ψ x = decoderClearData (v := v) ψ z.1 z.2.2 * decoderClearFresh v z.2.1 :=
  (congrFun (originalDecoderPackedInput_encoded (v := v) ψ) (x.1 ∘ Subtype.val,x.2)).symm

private theorem decoderInputProduct_sum {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (a : A → R → ℝ) (b : B → ℝ) (hB : ∑ x, b x = 1) :
    (∑ x : A × B × R, a x.1 x.2.2 * b x.2.1) = ∑ r, ∑ p, a p r := by
  rw [Fintype.sum_prod_type]
  have h (p : A) : (∑ x : B × R, a p x.2 * b x.1) = ∑ r, a p r := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by
      change (∑ x : B, a p r * b x) = a p r
      rw [← Finset.mul_sum,hB,mul_one]
  rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
  exact Finset.sum_congr rfl (fun p _ => h p)

private theorem clearHadamardBank_weight (v : ℕ) :
    (∑ x : ReadBank v, ∏ j, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (x j).1 (x j).2‖ ^ 2) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin 11 => fun x : BellRecord v =>
    ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2‖ ^ 2)]
  simp only [clearHadamardPair_weight,Finset.prod_const_one]

private theorem decoderPhysicalInput_weight {X A B R : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype R]
    (E : X ≃ A × B × R) (φ : X → ℂ) (p : A → R → ℂ) (q : B → ℂ)
    (hφ : ∀ x, φ x = p (E x).1 (E x).2.2 * q (E x).2.1) (hQ : ∑ b, ‖q b‖ ^ 2 = 1) :
    (∑ x, ‖φ x‖ ^ 2) = ∑ r : R, ∑ a : A, ‖p a r‖ ^ 2 := by
  let f (x : A × B × R) := ‖p x.1 x.2.2‖ ^ 2 * ‖q x.2.1‖ ^ 2
  have h (x : X) : ‖φ x‖ ^ 2 = f (E x) := by rw [hφ,norm_mul,mul_pow]
  exact (Finset.sum_congr rfl (fun x _ => h x)).trans
    ((E.sum_comp f).trans (decoderInputProduct_sum (fun a r => ‖p a r‖ ^ 2) (fun b => ‖q b‖ ^ 2) hQ))

private theorem clearHadamardBank_amplitude_weight (v : ℕ) :
    (∑ x : ReadBank v, ‖decoderClearFresh v x‖ ^ 2) = 1 := by
  simpa only [decoderClearFresh,norm_prod,Finset.prod_pow] using clearHadamardBank_weight v

/-- An arbitrary original addressed CNOT word preserves the clear
weight at each jointly held reference value. -/
theorem runAddressedCnotCipher_weight {v n : ℕ} {R : Type*}
    (gs : List (Fin 2 ↪ Fin n)) (ψ : RegisterBasis v n → R → ℂ) (r : R) :
    (∑ a : RegisterBasis v n, ‖runAddressedCnotCipher id gs ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change (∑ a : RegisterBasis v n, ‖runAddressedCnotCipher id gs (physicalCNOTAt g ψ) a r‖ ^ 2) = _
    rw [ih]
    exact Equiv.sum_comp (nativeCNOTAtEquiv g) (fun a => ‖ψ a r‖ ^ 2)

/-- The original clear inverse-CNOT program and its eleven fresh H
pairs preserve the total arbitrary joint clear input weight. -/
theorem originalDecoderClearPacked_weight {v : ℕ} {R : Type*} [Fintype R]
    (ψ : RegisterBasis v 42 → R → ℂ) :
    (∑ x : ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderClearPacked ψ (x.1 ∘ Subtype.val,x.2)‖ ^ 2) = ∑ r : R, ∑ a : RegisterBasis v 42, ‖ψ a r‖ ^ 2 := by
  calc
    _ = ∑ r : R, ∑ a : RegisterBasis v 42, ‖runThreeBlockCnot outerDecoderGates ψ a r‖ ^ 2 :=
      decoderPhysicalInput_weight (decoderInputMassBasis v R)
        (fun x => originalDecoderClearPacked ψ (x.1 ∘ Subtype.val,x.2)) (runThreeBlockCnot outerDecoderGates ψ)
        (decoderClearFresh v) (fun _ => rfl) (clearHadamardBank_amplitude_weight v)
    _ = _ := Finset.sum_congr rfl fun r _ => by
      rw [runThreeBlockCnot_eq_word,runAddressedCnotCipher_weight]

private theorem cleanDecoderEncodedInput_weight {v : ℕ} {R : Type*} [Fintype R]
    (ψ : Qubits 42 → R → ℂ) :
    (∑ x : ReadBank v × OriginalDecoderPadReference v R, ‖originalDecoderCleanBellInput ψ x‖ ^ 2) =
      ∑ r : R, ∑ a : RegisterBasis v 42, ‖decoderClearData ψ a r‖ ^ 2 :=
  decoderPhysicalInput_weight (decoderInputMassBasis v R) (originalDecoderCleanBellInput ψ) (decoderClearData ψ)
    (decoderClearFresh v) (decoderInputEncoded_entry ψ) (clearHadamardBank_amplitude_weight v)

/-- The original clean Bell input includes normalized data and eleven
normalized H pairs, with the complete arbitrary reference preserved. -/
theorem originalDecoderCleanBellInput_weight {v : ℕ} {R : Type*} [Fintype R] (η : R → ℂ) :
    (∑ x : ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderCleanBellInput (decodedPhaseInput η) x‖ ^ 2) = ∑ r : R, ‖η r‖ ^ 2 := by
  rw [cleanDecoderEncodedInput_weight]
  apply Finset.sum_congr rfl
  intro r _
  exact (encodeRegister_total_weight v 42 (Equiv.refl _) _ (decodedPhaseInput η) r).trans (decodedPhaseInput_weight η r)

private theorem bellPairBankDataFault_weight {v : ℕ} {R : Type*} [Fintype R]
    (d : Fin 11 → Pad (Positions v)) (ψ : ReadBank v → R → ℂ) :
    (∑ w : ReadBank v × R, ‖bellPairBankDataFault v 11 d ψ w.1 w.2‖ ^ 2) =
      ∑ w : ReadBank v × R, ‖ψ w.1 w.2‖ ^ 2 := by
  let T (w : ReadBank v) (i : Fin 11) := ((w i).1 + (d i).x,(w i).2)
  have hT : Function.Involutive T := by
    intro w
    funext i
    refine Prod.ext ?_ rfl
    change ((w i).1 + (d i).x) + (d i).x = (w i).1
    funext u
    exact (by decide : ∀ a b : ZMod 2, (a+b)+b=a) ((w i).1 u) ((d i).x u)
  let E := (hT.toPerm T).prodCongr (Equiv.refl R)
  have hSign (a : ZMod 2) : ‖PauliBinary.sign a‖ = 1 := by
    have h : a = 0 ∨ a = 1 := by decide +revert
    rcases h with rfl | rfl <;> simp
  calc
    _ = ∑ w : ReadBank v × R, ‖ψ (E w).1 (E w).2‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [bellPairBankDataFault, norm_mul,norm_prod,hSign,Finset.prod_const_one,one_mul]
      rfl
    _ = _ := E.sum_comp (fun w => ‖ψ w.1 w.2‖ ^ 2)

/-- Reconstructing the literal original one-bad decoder places the
normalized phase and H bank columns on the original Bell carrier.
The exact joint outside amplitude keeps its norm through this step. -/
theorem originalDecoderReconstructedRows_weight {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (η : R → ℂ) :
    (∑ x : ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderReconstructedRows π bad syn η x.1 x.2‖ ^ 2) = ∑ r : R, ‖η r‖ ^ 2 := by
  let q := originalDecoderReconstructedOutsidePauli bad syn
  let p (i : OriginalDecoderOutsideData) : Pad (Positions v) := ⟨(q i).x ∘ π,(q i).z ∘ π⟩
  let C := originalDecoderRetainedPauli (Ref := R) p
  let d := clearDecoderDataFault π (decoderMeasuredControlPads bad syn)
  let ψ := decodedPhaseInput η
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) ψ)
  have hC : Cᴴ * C = 1 := mul_eq_one_comm.mp (originalDecoderRetainedPauli_mul_adjoint p)
  rw [originalDecoderReconstructedRows_formula]
  change (∑ x : ReadBank v × OriginalDecoderPadReference v R,
    ‖(C *ᵥ bellPairBankDataFault v 11 d φ x.1) x.2‖ ^ 2) = _
  calc
    _ = ∑ x : ReadBank v × OriginalDecoderPadReference v R, ‖bellPairBankDataFault v 11 d φ x.1 x.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      let a := bellPairBankDataFault v 11 d φ w
      change nativePlainMass (C *ᵥ a) = nativePlainMass a
      exact nativePlainMass_isometry C hC a
    _ = ∑ x : ReadBank v × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 :=
      bellPairBankDataFault_weight d φ
    _ = _ := by
      change (∑ x : ReadBank v × OriginalDecoderPadReference v R, ‖originalDecoderCleanBellInput ψ x‖ ^ 2) = _
      rw [cleanDecoderEncodedInput_weight]
      apply Finset.sum_congr rfl
      intro r _
      exact (encodeRegister_total_weight v 42 (Equiv.refl _) _ ψ r).trans (decodedPhaseInput_weight η r)

end QSampVerif.TriorthogonalCCZ
