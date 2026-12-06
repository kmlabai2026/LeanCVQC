import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalReference

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

/-- Insert a clear physical register into the full prover basis with
an arbitrary correlated reference amplitude. The same position map
is held fixed under changes of the original independent target pads. -/
noncomputable def targetPlacedReferenceOperator {A B : Type*} [DecidableEq A]
    (read : B → A) (reference : B → ℂ) : Matrix B A ℂ :=
  Matrix.of fun x q => if read x = q then reference x else 0

theorem targetPlacedReferenceOperator_mulVec {A B : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (φ : A → ℂ) (x : B) :
    (targetPlacedReferenceOperator read reference *ᵥ φ) x = reference x * φ (read x) := by
  simp only [targetPlacedReferenceOperator,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Composition with the actual earlier operator preserves the exact
joint target factor and leaves its reference mass on the same basis. -/
theorem targetPlacedReference_afterOperator {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (K : Matrix C B ℂ) (φ : A → ℂ) (Ω : Matrix A A ℂ) :
    let E := targetPlacedReferenceOperator read reference
    (K * E) *ᵥ φ = K *ᵥ (fun x => reference x * φ (read x)) ∧
      refMass Ω (K * E) = refMass (E * Ω * Eᴴ) K := by
  intro E
  constructor
  · rw [← Matrix.mulVec_mulVec]
    exact congrArg (K *ᵥ ·) (funext (targetPlacedReferenceOperator_mulVec read reference φ))
  · unfold refMass
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem targetPlacedReference_rowGram {A B : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (reference : B → ℂ) (x y : B) :
    let E := targetPlacedReferenceOperator read reference
    (E * Eᴴ) x y = if read x = read y then reference x * star (reference y) else 0 := by
  intro E
  unfold E targetPlacedReferenceOperator
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  rw [Finset.sum_eq_single (read x)]
  · by_cases h : read x = read y
    · simp [h]
    · simp only [if_neg h,if_neg (Ne.symm h),star_zero,mul_zero]
  · intro a _ ha
    rw [if_neg (Ne.symm ha),zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Placing a completely mixed target ciphertext carries the original
spectator dyad on the same joint physical indices. The formula keeps
the off-diagonal spectator entries through every shared padded basis cell. -/
theorem targetPlacedReference_uniformDensity {A B R : Type*} [Fintype A] [DecidableEq A]
    (read : B → A) (outside : B → R) (reference : R → ℂ) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    let chart (x : B) := (read x,outside x)
    E * nativePacketUniformReference A * Eᴴ =
      (nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart := by
  intro E chart
  rw [nativePacketUniformReference,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,chart,
    Matrix.vecMulVec_apply,Pi.star_apply,Matrix.one_apply]
  rw [show (E * Eᴴ) x y = if read x = read y then reference (outside x) * star (reference (outside y)) else 0 from
    targetPlacedReference_rowGram read (reference ∘ outside) x y]
  by_cases h : read x = read y <;> simp only [h,if_true,if_false,mul_one,mul_zero,zero_mul]

/-- The chronological target reference bound can be evaluated directly
on the prepared mixed ciphertext and its original carried spectator. -/
theorem targetPlacedReference_uniformMass {A B R C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (read : B → A) (outside : B → R) (reference : R → ℂ) (K : Matrix C B ℂ) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    let chart (x : B) := (read x,outside x)
    refMass (nativePacketUniformReference A) (K * E) =
      refMass ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart) K := by
  intro E chart
  have hMass := (targetPlacedReference_afterOperator read (reference ∘ outside) K (0 : A → ℂ)
    (nativePacketUniformReference A)).2
  change refMass (nativePacketUniformReference A) (K * E) = refMass (E * nativePacketUniformReference A * Eᴴ) K at hMass
  rw [hMass,targetPlacedReference_uniformDensity read outside reference]

/-- The placed reference has at most the carried spectator mass.
An injective joint chart suffices, since missing chart cells have
nonnegative mass in the full product basis. -/
theorem targetPlacedReference_uniformTrace_le {A B R : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [Fintype R]
    (read : B → A) (outside : B → R) (reference : R → ℂ)
    (hChart : Function.Injective (fun x => (read x,outside x))) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    (E * nativePacketUniformReference A * Eᴴ).trace.re ≤ ∑ r, ‖reference r‖^2 := by
  intro E
  let chart : B ↪ A × R := ⟨fun x => (read x,outside x),hChart⟩
  let mass (p : A × R) := ‖reference p.2‖^2
  let weight := ((Fintype.card A : ℝ))⁻¹
  have hWeight : 0 ≤ weight := by unfold weight; positivity
  have hCast : (weight : ℂ) = (Fintype.card A : ℂ)⁻¹ := by
    simp only [weight,Complex.ofReal_inv,Complex.ofReal_natCast]
  have hDiag (x : B) :
      ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)) (chart x) (chart x)).re =
        weight * mass (chart x) := by
    simp only [nativePacketUniformReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,if_true,mul_one,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← hCast]
    change (((weight : ℂ) * (mass (chart x) : ℂ))).re = _
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  have hCells : ∑ x : B, mass (chart x) ≤ ∑ p : A × R, mass p := by
    calc
      _ = ∑ p ∈ (Finset.univ : Finset B).map chart, mass p := (Finset.sum_map _ _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => by unfold mass; positivity)
  rw [targetPlacedReference_uniformDensity read outside reference]
  change ((nativePacketUniformReference A ⊗ₖ Matrix.vecMulVec reference (star reference)).submatrix chart chart).trace.re ≤ _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum,hDiag,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hCells hWeight).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← mul_assoc,show weight = (Fintype.card A : ℝ)⁻¹ from rfl,inv_mul_cancel₀ hCard,one_mul]

/-- Every retained earlier instrument branch uses the same placed
chronological reference. Summing its refined records costs at most the
norm of the original carried amplitude. -/
theorem targetPlacedReference_uniformFamilyMass_le {A B R C S : Type*}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype R] [Fintype C] [Fintype S]
    (read : B → A) (outside : B → R) (reference : R → ℂ)
    (hChart : Function.Injective (fun x => (read x,outside x)))
    (K : S → Matrix C B ℂ) (hK : (∑ s, (K s)ᴴ * K s) ≤ 1) :
    let E := targetPlacedReferenceOperator read (reference ∘ outside)
    (∑ s, refMass (nativePacketUniformReference A) (K s * E)) ≤ ∑ r, ‖reference r‖^2 := by
  intro E
  let Ω := nativePacketUniformReference A
  let ρ := E * Ω * Eᴴ
  have hρ : ρ.PosSemidef := (nativePacketUniformReference_posSemidef A).mul_mul_conjTranspose_same E
  have hMass (s : S) : refMass Ω (K s * E) = refMass ρ (K s) :=
    (targetPlacedReference_afterOperator read (reference ∘ outside) (K s) (0 : A → ℂ) Ω).2
  calc
    _ = ∑ s, refMass ρ (K s) := Finset.sum_congr rfl fun s _ => hMass s
    _ ≤ _ := (referenceMass_family_le ρ hρ K hK).trans
      (targetPlacedReference_uniformTrace_le read outside reference hChart)

/-- The positive ideal prepared product supplies one common zero-step
operator for the original target column. It can retain every prior
literal prover operation and arbitrary spectator/reference amplitude. -/
theorem targetOriginalPhysicalProduct_afterOperator {v lam ambient n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (order : ℕ → Fin 3 → Bool)
    (read : Qubits ambient → TargetGateBoundaryBasis v lam C Unit 0)
    (reference : QState ambient) (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let base := fun _ : Unit => (1 : ℂ)
    let clear : B 0 → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore base) ∘ E
    let physical : QState ambient := fun x =>
      reference x * ((∏ q, cipherBasis v π (padComponents _ (p.1 q)) false ((read x).1 q)) *
        (targetGateFuturePad π split tracks b 0 (compiledTargetWord lam C).length p.2 *ᵥ
          targetClearGateFuture v lam C order 0 (compiledTargetWord lam C).length) (read x).2.1)
    let G : Matrix (Qubits n) (B 0) ℂ := K * targetPlacedReferenceOperator (E.symm ∘ read) reference
    K *ᵥ physical = G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 *ᵥ clear) := by
  intro B E base clear physical G
  let ψ := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0 *ᵥ clear
  have hPoint (x : Qubits ambient) : reference x * ψ (E.symm (read x)) = physical x := by
    have h := targetChronologicalInitialPad_clearProduct Unit hOut π split tracks b p (1 : Matrix Unit Unit ℂ)
      order base (E.symm (read x))
    change ψ (E.symm (read x)) = _ at h
    rw [E.apply_symm_apply,Matrix.one_mulVec] at h
    unfold base at h
    rw [mul_one] at h
    exact congrArg (reference x * ·) h
  have hPlace := (targetPlacedReference_afterOperator (E.symm ∘ read) reference K ψ
    (nativePacketUniformReference (B 0))).1
  exact (congrArg (K *ᵥ ·) (funext hPoint)).symm.trans hPlace.symm

end QSampVerif
