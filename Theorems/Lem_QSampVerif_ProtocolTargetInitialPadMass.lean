import Theorems.Lem_QSampVerif_ProtocolTargetInitialPadBank
import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalPadInput

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

private theorem targetInitialDyad_trace {A : Type} [Fintype A] (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace = (nativePlainMass ψ : ℂ) := by
  simp only [nativePlainMass,Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

/-- The independent original starting pads average the complete target
input dyad before any target report. The same earlier rectangular
operator acts on both sides. -/
theorem targetPhysicalInitialPad_rowDensity {v lam : ℕ} {C : TargetCircuit} {Outer : Type*}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix Outer (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity (G *ᵥ (pad p *ᵥ ψ))) =
    (nativePlainMass ψ : ℂ) • physicalConjugation G (nativePacketUniformReference B) := by
  intro B pad
  let P := OriginalTargetPadTape π split tracks b
  let tape : TargetPhysicalPadInput v lam C ≃ P := TargetPhysicalPadInput.tapeEquiv π split tracks b
  let D (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  let ρ := amplitudeDensity ψ
  let row (p : P) := amplitudeDensity (G *ᵥ (D p *ᵥ ψ))
  have hRow (p : P) : row p = physicalConjugation G (D p * ρ * (D p)ᴴ) := by
    unfold row ρ amplitudeDensity
    rw [← physicalConjugation_dyad G,← physicalConjugation_dyad (D p)]
    rfl
  have hPad : (Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ •
      (∑ p : OriginalTargetPadTape π split tracks b, D p * ρ * (D p)ᴴ) =
      (nativePlainMass ψ : ℂ) • nativePacketUniformReference B := by
    have h := targetChronologicalInitialPad_average hOut π split tracks b ρ
    rw [show ρ.trace = (nativePlainMass ψ : ℂ) from targetInitialDyad_trace ψ] at h
    exact h
  change (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
    (∑ p : TargetPhysicalPadInput v lam C, row (tape p)) = _
  have hCard : Fintype.card (TargetPhysicalPadInput v lam C) = Fintype.card (OriginalTargetPadTape π split tracks b) :=
    Fintype.card_congr (TargetPhysicalPadInput.tapeEquiv π split tracks b)
  have hSum : (∑ p : TargetPhysicalPadInput v lam C, row (tape p)) =
      ∑ p : OriginalTargetPadTape π split tracks b, row p :=
    (TargetPhysicalPadInput.tapeEquiv π split tracks b).sum_comp row
  rw [hCard,hSum]
  simpa only [map_smul,map_sum,← hRow] using congrArg (physicalConjugation G) hPad

private theorem targetPhysicalInitialClear_mass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : ℕ → Fin 3 → Bool) :
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    nativePlainMass (targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E) = 1 := by
  intro E
  rw [nativePlainMass_comp_equiv,targetClearLoadedGate_mass,targetClearInitialCore_mass]
  simp [nativePlainMass,targetGatePastBasis]

/-- For the original normalized zero, H and CCZ start, the full
physical density after the earlier operator is its image of the
uniform chronological reference. -/
theorem targetPhysicalInitialClear_averageDensity {v lam : ℕ} {C : TargetCircuit} {Outer : Type*}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix Outer (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let order (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
    let pad (p : TargetPhysicalPadInput v lam C) :=
      targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℂ)⁻¹ •
      (∑ p : TargetPhysicalPadInput v lam C, amplitudeDensity (G *ᵥ (pad p *ᵥ clear))) =
    physicalConjugation G (nativePacketUniformReference B) := by
  intro B E order clear pad
  simpa only [show nativePlainMass clear = 1 from targetPhysicalInitialClear_mass hOut split tracks order,
    Complex.ofReal_one,one_smul] using targetPhysicalInitialPad_rowDensity hOut π split tracks b G clear

/-- The input budget for each common target history is exactly the
original pad-averaged mass of its physical input under the same
earlier native operator. -/
theorem targetPhysicalInitialPad_refMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
      (∑ p : TargetPhysicalPadInput v lam C, bornWeight
        (G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0 *ᵥ ψ))) =
    nativePlainMass ψ * refMass (nativePacketUniformReference B) G := by
  intro B
  let P := OriginalTargetPadTape π split tracks b
  let _ : Fintype P := inferInstanceAs (Fintype (OriginalTargetPadTape π split tracks b))
  let tape := TargetPhysicalPadInput.tapeEquiv π split tracks b
  let pad (p : P) := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) p 0
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hPad (p : P) :
      refMass (pad p * ρ * (pad p)ᴴ) G = bornWeight (G *ᵥ (pad p *ᵥ ψ)) := by
    rw [show pad p * ρ * (pad p)ᴴ =
      Matrix.vecMulVec (pad p *ᵥ ψ) (star (pad p *ᵥ ψ)) from physicalConjugation_dyad (pad p) ψ ψ,
      refMass_ket]
    rfl
  have h := congrArg (fun D : Matrix B B ℂ => refMass D G)
    (targetChronologicalInitialPad_average hOut π split tracks b ρ)
  change refMass ((Fintype.card (OriginalTargetPadTape π split tracks b) : ℂ)⁻¹ •
    (∑ p : OriginalTargetPadTape π split tracks b, pad p * ρ * (pad p)ᴴ)) G =
    refMass (ρ.trace • nativePacketUniformReference B) G at h
  rw [show ρ.trace = (nativePlainMass ψ : ℂ) from targetInitialDyad_trace ψ, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] at h
  simp only [refMass_realScale,refMass_sum,hPad] at h
  change (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
    (∑ p : TargetPhysicalPadInput v lam C, bornWeight (G *ᵥ (pad (tape p) *ᵥ ψ))) = _
  rw [Fintype.card_congr tape, tape.sum_comp (fun p => bornWeight (G *ᵥ (pad p *ᵥ ψ)))]
  exact h

/-- For the literal clear gate-start product the reference budget is
the padded mass itself. This is the budget batch carried through
the original target high-weight estimate. -/
theorem targetPhysicalInitialClear_refMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks 0
    let E := Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let order (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let clear : B → ℂ := targetClearLoadedGate order 0 (targetClearInitialCore (fun _ : Unit => 1)) ∘ E
    (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
      (∑ p : TargetPhysicalPadInput v lam C, bornWeight
        (G *ᵥ (targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ) (p.tape π split tracks b) 0 *ᵥ clear))) =
    refMass (nativePacketUniformReference B) G := by
  intro B E order clear
  have h := targetPhysicalInitialPad_refMass hOut π split tracks b G clear
  have hClear : nativePlainMass clear = 1 := targetPhysicalInitialClear_mass hOut split tracks order
  simpa only [hClear,one_mul] using h

end QSampVerif
