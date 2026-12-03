import Theorems.Lem_QSampVerif_CCZOneBadPostUse

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ PauliBinary
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- At one fixed ciphertext history the sum of the accepted one-bad
coefficients times any honest subnormalized continuation weights stays
below the same outer reference budget. The actual reconstructed Pauli
is carried through the terminal ciphertext map on every refinement. -/
theorem nativeUseBadPostCCZ_decoderWeightedReference_le {S B : Type*}
    [Fintype S] [DecidableEq S] [Fintype B]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (mask : ∀ k, W v k) (hMagic : nativePlainMass magic ≤ 1)
    (G : Matrix B (BinaryWord (DecoderPositions (Positions v)) × S) ℂ)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    ∀ mods : J → SyndromeRegisters (Pad (Positions v)), ∀ weight : J → ℝ, (∀ j, weight j ≤ 1) →
    let ρ := (s : ℂ) • ((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
      (BinaryWord (DecoderPositions (Positions v))) ℂ) ⊗ₖ Ω)
    let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
    (∑ j : J, weight j * ‖oneBadCoefficient v bad (K j) (unpermuteSyndromeFlips π (mods j))‖^2 *
      refMass ρ (G * (decoderTerminalPauli bad (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ refMass ρ G := by
  dsimp only
  intro mods weight hWeight
  let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
  let ρ := (s : ℂ) • ((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
    (BinaryWord (DecoderPositions (Positions v))) ℂ) ⊗ₖ Ω)
  let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
  let α (j : J) := oneBadCoefficient v bad (K j) (unpermuteSyndromeFlips π (mods j))
  have hRef (j : J) : refMass ρ (G * (decoderTerminalPauli bad (mods j) ⊗ₖ (1 : Matrix S S ℂ))) = refMass ρ G :=
    terminalDecoderResidual_referenceMass bad (mods j) G Ω s
  have hPos : ρ.PosSemidef := (Matrix.PosSemidef.one.kronecker hΩ).smul (by exact_mod_cast hs)
  have hMass : 0 ≤ refMass ρ G := (RCLike.nonneg_iff.mp (hPos.mul_mul_conjTranspose_same G).trace_nonneg).1
  change (∑ j : J, weight j * ‖α j‖^2 *
      refMass ρ (G * (decoderTerminalPauli bad (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ refMass ρ G
  simp only [hRef,← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right ?_ hMass).trans_eq (one_mul _)
  calc
    (∑ j : J, weight j * ‖α j‖^2) ≤ ∑ j : J, ‖α j‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_of_le_one_left (sq_nonneg _) (hWeight j)
    _ ≤ 1 := nativeUseBadPostCCZ_coefficient_mass_le v split tr π bad magic mask hMagic
      (fun j => unpermuteSyndromeFlips π (mods j))

end QSampVerif.CCZInjection
