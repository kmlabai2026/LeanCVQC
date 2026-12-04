import Theorems.Lem_QSampVerif_ProtocolTargetInitialCipherProduct
import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalReference

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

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
