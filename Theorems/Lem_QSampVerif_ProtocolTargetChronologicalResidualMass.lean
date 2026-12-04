import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalResidualAverage

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev End (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length+C.outW.length

/-- The final original mask average may retain an arbitrary coherent
outside register. Its marginal is combined with the maximally mixed
physical bank before applying the same outer ciphertext operator. -/
theorem targetChronologicalResidual_rowDensity {v lam : ℕ} {C : TargetCircuit} {R : Type} {Outer : Type*}
    [Fintype R] [DecidableEq R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (G : Matrix Outer (targetChronologicalBasis v lam C R hOut split tracks (End lam C)) ℂ)
    (ψ : targetChronologicalBasis v lam C R hOut split tracks (End lam C) → ℂ) :
    let E := targetChronologicalResidualBankBasis v lam C R hOut split tracks
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix R R ℂ) s (End lam C)
    let ρ' := (amplitudeDensity ψ).submatrix E.symm E.symm
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut, amplitudeDensity (G *ᵥ (pad s *ᵥ ψ))) =
    physicalConjugation G ((liveReference (TargetResidualPacketIndex lam C hOut → Report v)
      (traceExtracted ρ')).submatrix E E) := by
  intro E pad ρ'
  let ρ := amplitudeDensity ψ
  have hRow (s : OriginalTargetResidualPads v lam C hOut) :
      amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)) = physicalConjugation G (pad s * ρ * (pad s)ᴴ) := by
    rw [amplitudeDensity,← physicalConjugation_dyad G,← physicalConjugation_dyad (pad s)]
    rfl
  simp only [hRow,← map_sum,← map_smul]
  exact congrArg (physicalConjugation G)
    (targetChronologicalResidual_average (lam := lam) (C := C) (R := R) hOut π split tracks ρ)

/-- When the source reference has already been incorporated in the
ciphertext operator, the remaining original pads produce the uniform
reference of the entire final chronological register. -/
theorem targetChronologicalResidual_average_one {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (ρ : Matrix (targetChronologicalBasis v lam C Unit hOut split tracks (End lam C))
      (targetChronologicalBasis v lam C Unit hOut split tracks (End lam C)) ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks (End lam C)
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (End lam C)
        P * ρ * Pᴴ) = ρ.trace • nativePacketUniformReference B := by
  intro B
  let E := targetChronologicalResidualBankBasis v lam C Unit hOut split tracks
  let M : Matrix B B ℂ := (liveReference (TargetResidualPacketIndex lam C hOut → Report v)
    (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E
  have hAverage : (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s : OriginalTargetResidualPads v lam C hOut,
        let P := targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (End lam C)
        P * ρ * Pᴴ) = M :=
    targetChronologicalResidual_average (lam := lam) (C := C) (R := Unit) hOut π split tracks ρ
  have hMix : M = ρ.trace • nativePacketUniformReference B :=
    @liveReference_reindex_trace_unit B (TargetResidualPacketIndex lam C hOut → Report v)
      inferInstance inferInstance inferInstance inferInstance E ρ
  exact hAverage.trans hMix

private theorem amplitudeDensity_trace_of_born {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace = (bornWeight ξ : ℂ) := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,bornWeight,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The weight of each compatible clear row is its ordinary Born
weight times the uniform-reference mass of its same complete native
ciphertext operator. This identity uses every original residual pad. -/
theorem targetChronologicalResidual_rowMass {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks (End lam C)) ℂ)
    (ψ : targetChronologicalBasis v lam C Unit hOut split tracks (End lam C) → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks (End lam C)
    let pad (s : OriginalTargetResidualPads v lam C hOut) :=
      targetChronologicalResidualPad hOut π split tracks (1 : Matrix Unit Unit ℂ) s (End lam C)
    (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ *
      (∑ s : OriginalTargetResidualPads v lam C hOut, bornWeight (G *ᵥ (pad s *ᵥ ψ))) =
    (amplitudeDensity ψ).trace.re * refMass (nativePacketUniformReference B) G := by
  intro B pad
  let ρ := amplitudeDensity ψ
  have hConj (s : OriginalTargetResidualPads v lam C hOut) :
      amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)) = physicalConjugation G (pad s * ρ * (pad s)ᴴ) := by
    rw [amplitudeDensity,← physicalConjugation_dyad G,← physicalConjugation_dyad (pad s)]
    rfl
  have hMean := congrArg (physicalConjugation G)
    (targetChronologicalResidual_average_one (lam := lam) (C := C) hOut π split tracks ρ)
  have hTrace : ρ.trace.im = 0 := by
    unfold ρ amplitudeDensity
    simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_im]
  change physicalConjugation G ((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s, pad s * ρ * (pad s)ᴴ)) = _ at hMean
  simp only [map_smul,map_sum,← hConj] at hMean
  have h := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re) hMean
  change (((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹ •
      (∑ s, amplitudeDensity (G *ᵥ (pad s *ᵥ ψ)))).trace.re) =
    (ρ.trace • physicalConjugation G (nativePacketUniformReference B)).trace.re at h
  simp only [Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,Complex.mul_re,hTrace,zero_mul,sub_zero,
    amplitudeDensity_trace_of_born,← Complex.ofReal_sum,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero] at h
  have hScale :
      ((Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℂ)⁻¹).re =
        (Fintype.card (OriginalTargetResidualPads v lam C hOut) : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
  rwa [hScale] at h

end QSampVerif
