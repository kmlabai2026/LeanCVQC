import Theorems.Lem_QSampVerif_CCZDecoderReduction
import Theorems.Lem_QSampVerif_PhysicalCrossTerms

set_option autoImplicit false
set_option maxRecDepth 1800
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private theorem weightedRefMass_le {A B J : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (C : J → Matrix B A ℂ) (w : J → ℝ)
    (h : (∑ j, w j • ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, w j * refMass ρ (C j)) ≤ ρ.trace.re := by
  have hp := physicalCrossTerm_self_nonneg (1 - ∑ j, w j • ((C j)ᴴ * C j))
    ρ (Matrix.le_iff.mp h) hρ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re] at hp
  refine (le_of_sub_nonneg hp).trans_eq' ?_
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, refMass]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.trace_mul_cycle (C j)ᴴ (C j) ρ, Matrix.trace_mul_cycle ρ (C j)ᴴ (C j)]

/-- The joint accepted one-bad branches retain their ciphertext reference budget
after the reconstructed Pauli is propagated through the actual decoder and
absorbed into its potentially report-dependent final residual. -/
theorem oneBadDecoder_joint_referenceBudget {S B J : Type*}
    [Fintype S] [DecidableEq S] [Fintype B] [Fintype J]
    (v : ℕ) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (mods : J → SyndromeRegisters (Pad (Positions v)))
    (K : J → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (C : J → Matrix B (BinaryWord (DecoderPositions (Positions v)) × S) ℂ)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    let ρ := (s : ℂ) • (((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
      (BinaryWord (DecoderPositions (Positions v))) ℂ)) ⊗ₖ Ω)
    let q j := ‖oneBadCoefficient v i (K j) (unpermuteSyndromeFlips π (mods j))‖ ^ 2
    (∑ j, q j * refMass ρ
      (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re := by
  let ρ := (s : ℂ) • (((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
    (BinaryWord (DecoderPositions (Positions v))) ℂ)) ⊗ₖ Ω)
  let w j := ‖oneBadCoefficient v i (K j) (unpermuteSyndromeFlips π (mods j))‖ ^ 2
  change (∑ j, w j * refMass ρ
    (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re
  have hρ : ρ.PosSemidef := by
    exact (Matrix.PosSemidef.one.kronecker hΩ).smul (by exact_mod_cast hs)
  have hb := oneBadCoefficient_joint_budget v i K C (fun j => unpermuteSyndromeFlips π (mods j)) hJoint
  have hP (j : J) : refMass ρ (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ))) =
      refMass ρ (C j) :=
    terminalDecoderResidual_referenceMass i (mods j) (C j) Ω s
  simp only [hP]
  exact weightedRefMass_le ρ hρ C w hb

end QSampVerif.TriorthogonalCCZ
