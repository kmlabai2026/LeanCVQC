import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearMass

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev Ch := MBQCOriginalKeyCharacter

private theorem norm_sign (i : ZMod 2) : ‖PauliBinary.sign i‖ = 1 := by
  obtain h | h := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i <;> simp [h]

private theorem feedback_norm (mode : MBQCHorizontalMode) (f : Ch) (d : W) :
    ‖mbqcOriginalCharacterFeedback mode f d‖ = 1 := by
  unfold mbqcOriginalCharacterFeedback
  split
  · exact norm_sign _
  · exact norm_one

/-- A recorded horizontal Fourier part contributes solely a bounded
local angle coefficient and its norm-one copied feedback phase. -/
theorem mbqcOriginalHorizontalCharacterLocal_norm_le (mode : MBQCHorizontalMode) (f g : Ch) (d : W) (b : Bool) :
    ‖mbqcOriginalHorizontalCharacterLocal mode f g d b‖ ≤ 1 := by
  unfold mbqcOriginalHorizontalCharacterLocal
  rw [norm_mul,feedback_norm,one_mul]
  exact norm_angleComponent_le_one _ _ _

/-- An uncharged original copy has one nonzero Fourier part, and this
part contributes its prescribed clear coefficient exactly. -/
theorem mbqcOriginalHorizontalCharacterLocal_zero (mode : MBQCHorizontalMode) (d : W) (b : Bool) :
    mbqcOriginalHorizontalCharacterLocal mode (0,0) (0,0) d b = if b then 0 else 1 := by
  have hFeedback : mbqcOriginalCharacterFeedback mode (0,0) d = 1 := by
    unfold mbqcOriginalCharacterFeedback
    split <;> simp [PauliBinary.sign_zero]
  have hCZ : (mbqcOriginalCZCharacter (0,0) (0,0)).2 = (0,0) := by decide
  rw [mbqcOriginalHorizontalCharacterLocal,hCZ,hFeedback,one_mul]
  cases b <;> norm_num [angleComponent,equatorCharacter]

theorem mbqcOriginalHorizontalCharacterGaugeIndex_zero :
    mbqcOriginalHorizontalCharacterGaugeIndex (0,0) (0,0) false = 0 := by decide

private theorem refMass_phase {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix A A ℂ) (K : Matrix B A ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    refMass ρ (c • K) = refMass ρ K := by
  have hNorm : star c * c = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  simp only [refMass,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hNorm,one_smul]

/-- The absorbed measured-word character preserves the joint original
reference with an arbitrary carried state on the unmeasured register. -/
theorem mbqcMeasuredCharacterGauge_reference {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (q : W × W) (ρ : Matrix A A ℂ) (K : Matrix B (W × A) ℂ) :
    let Ω := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ ρ
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    refMass Ω (K * Q) = refMass Ω K := by
  intro Ω Q
  have hKeep : Q * Ω * Qᴴ = Ω := by
    have hQ : Q * Qᴴ = 1 := mul_eq_one_comm.mp (mbqcMeasuredCharacterGauge_isometry (A := A) q)
    have hComm : Q * Ω = Ω * Q := by
      simp only [Q,Ω,mbqcMeasuredCharacterGauge,← Matrix.mul_kronecker_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
    rw [hComm,Matrix.mul_assoc,hQ,Matrix.mul_one]
  simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [show Q * (Ω * (Qᴴ * Kᴴ)) = (Q*Ω*Qᴴ) * Kᴴ by simp only [Matrix.mul_assoc],hKeep]

/-- For a fixed Fourier part and prescribed public angle, the actual
outer coefficients over all original raw replies and Pauli labels
spend exactly the reference entering the public basis inverse. -/
theorem mbqcOriginalHorizontalCharacterOuter_reference {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (f g : Ch) (b : Bool)
    (ρ : Matrix (Bool × R) (Bool × R) ℂ) (M : Matrix (Qubits n) (W × (Bool × R)) ℂ) :
    let Ω := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ ρ
    let Q := mbqcMeasuredCharacterGauge (A := Bool × R) (mbqcOriginalHorizontalCharacterGaugeIndex f g b)
    let msg := List.ofFn (phaseBits δ)
    let outer (raw : Qubits s.outW.length) (q : W × W) := equatorCharacter f.1 (-δ) •
      measuredPauliCoeff (nativeMBQCDirectRound s cap msg M raw * Q) q
    (∑ raw : Qubits s.outW.length, ∑ q : W × W, refMass ρ (outer raw q)) = refMass Ω M := by
  intro Ω Q msg outer
  have h (raw : Qubits s.outW.length) (q : W × W) : refMass ρ (outer raw q) =
      refMass ρ (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (M*Q) raw q) := by
    unfold outer
    rw [refMass_phase _ _ _ (norm_equatorCharacter _ _),← nativeMBQCDirectRound_comp,
      nativeMBQCDirectRound_measuredPauliCoeff]
  simp only [h]
  exact (nativePacketResponsePauli_reference s (nativeMBQCDirectClippedWord cap) msg (M*Q) ρ).trans
    (mbqcMeasuredCharacterGauge_reference _ ρ M)

private theorem bornWeight_boundedScalar {A : Type*} [Fintype A] (c : ℂ) (hc : ‖c‖ ≤ 1) (u : A → ℂ) :
    bornWeight (c • u) ≤ bornWeight u := by
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [norm_nonneg c]

private theorem measuredRow_mass_le {R : Type*} [Fintype R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (q : W × W) :
    (∑ d ∈ Finset.univ.filter (fun d => nativeMBQCOriginalHorizontalPass mode d),
      bornWeight (mbqcMeasuredRowClear mode ψ q d)) ≤ bornWeight ψ := by
  let pass := nativeMBQCOriginalHorizontalPass mode
  have hMass (u : W → Bool × R → ℂ) :
      bornWeight (decodedCopyVector pass u) = ∑ d ∈ Finset.univ.filter (fun d => pass d), bornWeight (u d) := by
    rw [bornWeight,Fintype.sum_prod_type,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    cases h : pass d <;> simp [decodedCopyVector,bornWeight,h]
  rw [← hMass]
  cases mode with
  | real γ => exact bornWeight_teleportCopyRecord_le q ψ (nativeMBQCOriginalHorizontalPass (.real γ))
  | trap checked => exact TrapCopy.bornWeight_trapDecodedPauliRecord_le q ψ (nativeMBQCOriginalHorizontalPass (.trap checked))

/-- Each individual Fourier part has contractive total original clear
row mass, with the same copied pass condition and arbitrary spectator. -/
theorem mbqcOriginalHorizontalCharacterClear_mass_le {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (f g : Ch) (b : Bool) (q : W × W) :
    let e := nativeMBQCMeasuredChart R
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
    let Q := mbqcMeasuredCharacterGauge (A := Bool × R) (mbqcOriginalHorizontalCharacterGaugeIndex f g b)
    let clear d := mbqcOriginalHorizontalCharacterLocal mode f g d b •
      mbqcMeasuredRowClear mode (Qᴴ *ᵥ (U *ᵥ ψ)) q d
    (∑ d ∈ Finset.univ.filter (fun d => nativeMBQCOriginalHorizontalPass mode d), bornWeight (clear d)) ≤
      bornWeight ψ := by
  intro e U Q clear
  have hN : (mbqcHorizontalKnownTransform mode.angle)ᴴ * mbqcHorizontalKnownTransform mode.angle = 1 :=
    mul_eq_one_comm.mp (mbqcHorizontalKnownTransform_rightGram mode.angle)
  have hU : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hN,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  have hQ : (Qᴴ)ᴴ * Qᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (mbqcMeasuredCharacterGauge_isometry (A := Bool × R) _)
  calc
    _ ≤ ∑ d ∈ Finset.univ.filter (fun d => nativeMBQCOriginalHorizontalPass mode d),
        bornWeight (mbqcMeasuredRowClear mode (Qᴴ *ᵥ (U *ᵥ ψ)) q d) := by
      apply Finset.sum_le_sum
      intro d _
      exact bornWeight_boundedScalar _ (mbqcOriginalHorizontalCharacterLocal_norm_le mode f g d b) _
    _ ≤ bornWeight (Qᴴ *ᵥ (U *ᵥ ψ)) := measuredRow_mass_le mode _ q
    _ = _ := by rw [bornWeight_isometry _ hQ,bornWeight_isometry _ hU]

end

end QSampVerif.NativeFixedTranscript
