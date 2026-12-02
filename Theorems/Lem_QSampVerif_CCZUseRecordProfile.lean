import Theorems.Lem_QSampVerif_CCZInjection
import Theorems.Lem_QSampVerif_EncryptedControlledCNOTRaw
import Theorems.Lem_QSampVerif_EncryptedHadamardRawRecord

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open PauliBinary TrapCode
open scoped Matrix Classical

/-- The raw report of an injection contains four Hadamard Bell pairs, the two
four-pair layers of each of three selected CNOTs, and the direct X/Z/Z reports. -/
abbrev UseRawRecord (v : ℕ) :=
  (Fin 4 → BellRecord v) × (Fin 3 → Fin 8 → BellRecord v) × (Fin 3 → Report v)

/-- The Bell labels are retained alongside the native injection's three logical readouts. -/
abbrev UseDecodedRecord := (Fin 4 → BellLabel) × (Fin 3 → Fin 8 → BellLabel) × Reports

theorem card_useRawRecord (v : ℕ) :
    Fintype.card (UseRawRecord v) = Fintype.card (Report v) ^ 59 := by
  simp only [UseRawRecord, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

theorem card_useDecodedRecord : Fintype.card UseDecodedRecord = 2 ^ 59 := by
  norm_num [UseDecodedRecord, Reports, Fintype.card_prod, Fintype.card_fun]

private theorem cnot_report_weight : (plusTrapScale (Fin 2) ^ 8) *
    star (plusTrapScale (Fin 2) ^ 8) = ((2 : ℂ) ^ 16)⁻¹ := by
  have he : (plusTrapScale (Fin 2)) = (2 : ℂ)⁻¹ := by
    unfold plusTrapScale
    rw [Fintype.card_fin, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [he, star_pow, star_inv₀, star_ofNat, ← pow_add, inv_pow]

/-- Joint raw and decoded weight of a complete ideal use transcript after pulling out
its three native logical measurement amplitudes. The four Hadamard branches have
weight 1/4, and the three controlled CNOTs have weight 1/65536 each. -/
noncomputable def idealUseReportScale (v : ℕ) : ℂ :=
  (((Fintype.card (BellRecord v) : ℂ)⁻¹ * (4 : ℂ)⁻¹) ^ 4) *
  (((Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ *
      ((plusTrapScale (Fin 2) ^ 8) * star (plusTrapScale (Fin 2) ^ 8))) ^ 3) *
  ((Fintype.card (Report v) : ℂ)⁻¹ ^ 3)

/-- The exact scalar product assembled from the published four H, three controlled
CNOT and three direct basis-readout subroutines. -/
theorem idealUseReportScale_eq (v : ℕ) :
    idealUseReportScale v = (Fintype.card (UseRawRecord v) : ℂ)⁻¹ * ((2 : ℂ) ^ 56)⁻¹ := by
  rw [idealUseReportScale, card_useRawRecord, cnot_report_weight]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow]
  have ht : (4 : ℂ)⁻¹ = ((2 : ℂ) ^ 2)⁻¹ := by norm_num
  rw [ht]
  simp only [mul_pow, ← inv_pow, ← pow_mul]
  ring

/-- The ideal complete recorded branch, with the arbitrary data/reference density kept. -/
noncomputable def idealRecordedUseDensity {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {v : ℕ} (_raw : UseRawRecord v) (b : UseDecodedRecord)
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) : Matrix (Bits × Ref) (Bits × Ref) ℂ :=
  idealUseReportScale v • (krausComplex Ref b.2.2 * ρ * (krausComplex Ref b.2.2)ᴴ)

/-- Each complete ideal recorded branch is the same CCZ channel, with exact
uniform weight over both retained raw and decoded transcripts. -/
theorem idealRecordedUseDensity_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {v : ℕ} (raw : UseRawRecord v) (b : UseDecodedRecord)
    (ρ : Matrix (Bits × Ref) (Bits × Ref) ℂ) :
    idealRecordedUseDensity raw b ρ =
      ((Fintype.card (UseRawRecord v) : ℂ)⁻¹ * (Fintype.card UseDecodedRecord : ℂ)⁻¹) •
        (cczOnReferenceComplex Ref * ρ * (cczOnReferenceComplex Ref)ᴴ) := by
  have hScale : (branchScale : ℂ) * star (branchScale : ℂ) = ((2 : ℂ) ^ 3)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, branchScale, ← pow_two, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Complex.ofReal_inv]
    norm_num
  simp only [idealRecordedUseDensity, krausComplex_eq, Matrix.smul_mul, Matrix.conjTranspose_smul,
    Matrix.mul_smul, smul_smul]
  rw [mul_comm (star (branchScale : ℂ)), hScale, idealUseReportScale_eq, card_useDecodedRecord]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_assoc, ← mul_inv_rev, ← pow_add]

end QSampVerif.CCZInjection
