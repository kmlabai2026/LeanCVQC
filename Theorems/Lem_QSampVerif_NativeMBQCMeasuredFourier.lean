import Theorems.Lem_QSampVerif_NativeMBQCMeasuredChart
import Theorems.Lem_QSampVerif_NativeMBQCCharacterCross

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The selected Hermitian Pauli in the one-bit binary measurement
coordinate, retaining the phase of a possible Y. -/
def nativeMBQCAnglePauli (ν : ZMod 8) (odd : Bool) : Matrix W W ℂ :=
  (anglePauli ν odd).submatrix nativeMBQCMeasuredBit nativeMBQCMeasuredBit

private def gaugeSign (ν : ZMod 8) (odd : Bool) (p : W × W) : ℂ :=
  PauliBinary.sign (equatorParity ν * p.1 0) * (if odd then PauliBinary.sign (p.2 0) else 1)

private theorem nativeMBQCAnglePauli_gauge (ν : ZMod 8) (odd : Bool) (p : W × W) :
    let Q := nativeMBQCAnglePauli ν odd
    Q * binaryPad p.1 p.2 * Q = gaugeSign ν odd p • binaryPad p.1 p.2 := by
  intro Q
  rw [← nativeMBQCMeasuredPad p]
  unfold Q nativeMBQCAnglePauli gaugeSign
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,anglePauli_gauge]
  rfl

/-- The public phase and each bounded private cosine/sine coefficient
used when a retained equatorial character reaches a measured vertex. -/
def nativeMBQCAngleCoefficient (ν γ δ : ZMod 8) (odd : Bool) : ℂ :=
  equatorCharacter ν (-δ) * angleComponent ν γ odd

theorem norm_nativeMBQCAngleCoefficient_le_one (ν γ δ : ZMod 8) (odd : Bool) :
    ‖nativeMBQCAngleCoefficient ν γ δ odd‖ ≤ 1 := by
  simp only [nativeMBQCAngleCoefficient,norm_mul,norm_equatorCharacter,one_mul]
  exact norm_angleComponent_le_one ν γ odd

/-- The retained private angle character, expressed using only the
published command and the consumed Pauli masks. -/
def nativeMBQCReindexedAngleCharacter (ν γ δ : ZMod 8) (p : W × W) : ℂ :=
  equatorCharacter ν (-δ) * PauliBinary.sign (equatorParity ν * p.1 0) *
    (angleComponent ν γ false + PauliBinary.sign (p.2 0) * angleComponent ν γ true)

theorem nativeMBQCReindexedAngleCharacter_eq (ν γ δ t : ZMod 8) (p : W × W)
    (h : δ = teleportInstruction γ (p.2 0) t (p.1 0)) :
    nativeMBQCReindexedAngleCharacter ν γ δ p = equatorCharacter ν (equatorPadExponent (p.2 0) t) := by
  rw [nativeMBQCReindexedAngleCharacter,h,equatorCharacter_measurement]

private theorem retainedPaddedBranch_angleGauge {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (P : Matrix A A ℂ) (d : W) (p : W × W) (ν : ZMod 8) (e : Bool) :
    let Q := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix A A ℂ)
    (retainedPaddedBranch (M * Q) d p * ((1 : Matrix W W ℂ) ⊗ₖ P)) * Q =
      gaugeSign ν e p • (retainedPaddedBranch M d p * ((1 : Matrix W W ℂ) ⊗ₖ P)) := by
  intro Q
  have hQ : Q * (binaryPad p.1 p.2 ⊗ₖ P) * Q = gaugeSign ν e p • (binaryPad p.1 p.2 ⊗ₖ P) := by
    unfold Q
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      nativeMBQCAnglePauli_gauge,Matrix.smul_kronecker]
  rw [← selectOriginalRaw_pad,← selectOriginalRaw_pad]
  have h : M * Q * (binaryPad p.1 p.2 ⊗ₖ P) * Q =
      gaugeSign ν e p • (M * (binaryPad p.1 p.2 ⊗ₖ P)) := by
    rw [show M * Q * (binaryPad p.1 p.2 ⊗ₖ P) * Q =
      M * (Q * (binaryPad p.1 p.2 ⊗ₖ P) * Q) by simp only [Matrix.mul_assoc],hQ,Matrix.mul_smul]
  have hCut := Matrix.submatrix_mul (M * Q * (binaryPad p.1 p.2 ⊗ₖ P)) Q
    (fun y => (d+p.1,y)) id id Function.bijective_id
  simp only [Matrix.submatrix_id_id] at hCut
  rw [← hCut,h]
  rfl

/-- Absorb a Fourier character at one actual measured Pauli branch.
Each term acts with the same one-qubit Pauli in the outer ciphertext
operator and in the private plaintext, and leaves the raw branch fixed. -/
theorem nativeMBQCMeasuredAngleBranch {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (P : Matrix A A ℂ) (d : W) (p : W × W) (ν γ δ : ZMod 8) :
    let Q (e : Bool) := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix A A ℂ)
    let lift := (1 : Matrix W W ℂ) ⊗ₖ P
    nativeMBQCReindexedAngleCharacter ν γ δ p • (retainedPaddedBranch M d p * lift) =
      ∑ e : Bool, nativeMBQCAngleCoefficient ν γ δ e •
        (retainedPaddedBranch (M * Q e) d p * lift * Q e) := by
  intro Q lift
  have hGauge (e : Bool) : retainedPaddedBranch (M * Q e) d p * lift * Q e =
      gaugeSign ν e p • (retainedPaddedBranch M d p * lift) :=
    retainedPaddedBranch_angleGauge M P d p ν e
  simp only [hGauge,smul_smul,Fintype.sum_bool,← add_smul]
  unfold nativeMBQCReindexedAngleCharacter nativeMBQCAngleCoefficient gaugeSign
  simp only [Bool.false_eq_true,if_false,if_true,mul_one]
  congr 1
  ring

/-- The binary gauge from a computational key is absorbed at the
measured branch without adding an angle component. -/
theorem nativeMBQCMeasuredBinaryBranch {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (P : Matrix A A ℂ) (d : W) (p : W × W) (η : ZMod 2) :
    let Q := nativeMBQCAnglePauli 0 (decide (η = 1)) ⊗ₖ (1 : Matrix A A ℂ)
    let lift := (1 : Matrix W W ℂ) ⊗ₖ P
    PauliBinary.sign (η * p.2 0) • (retainedPaddedBranch M d p * lift) =
      retainedPaddedBranch (M * Q) d p * lift * Q := by
  intro Q lift
  have h := retainedPaddedBranch_angleGauge M P d p 0 (decide (η = 1))
  dsimp only at h
  have hη : ∀ η : ZMod 2, η = 0 ∨ η = 1 := by decide
  rcases hη η with he | he <;> simpa [Q,lift,gaugeSign,he,show equatorParity 0 = 0 from rfl] using h.symm

/-- A computational character inherited from CZ and an equatorial
character at the same measured vertex still use only the two angle
choices. Both inserted Pauli operations stay local. -/
theorem nativeMBQCMeasuredAngleBinaryBranch {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (P : Matrix A A ℂ) (d : W) (p : W × W)
    (ν γ δ : ZMod 8) (η : ZMod 2) :
    let Q₀ := nativeMBQCAnglePauli 0 (decide (η = 1)) ⊗ₖ (1 : Matrix A A ℂ)
    let Q (e : Bool) := nativeMBQCAnglePauli ν e ⊗ₖ (1 : Matrix A A ℂ)
    let lift := (1 : Matrix W W ℂ) ⊗ₖ P
    (nativeMBQCReindexedAngleCharacter ν γ δ p * PauliBinary.sign (η * p.2 0)) • (retainedPaddedBranch M d p * lift) =
      ∑ e : Bool, nativeMBQCAngleCoefficient ν γ δ e •
        (retainedPaddedBranch (M * Q₀ * Q e) d p * lift * Q e * Q₀) := by
  intro Q₀ Q lift
  have hBin : PauliBinary.sign (η * p.2 0) • (retainedPaddedBranch M d p * lift) =
      retainedPaddedBranch (M * Q₀) d p * lift * Q₀ :=
    nativeMBQCMeasuredBinaryBranch M P d p η
  have hAngle := nativeMBQCMeasuredAngleBranch (M * Q₀) P d p ν γ δ
  dsimp only at hAngle
  rw [← smul_smul,hBin,← Matrix.smul_mul,hAngle,Matrix.sum_mul]
  simp only [Matrix.smul_mul,Q,lift]

/-- Both equatorial characters can be absorbed before summing the common
original masks. Each side adds one binary choice, and the ensuing
measured Pauli label is shared across the entire cross term. -/
theorem nativeMBQCMeasuredAngle_twirl_cross {A B C : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (N : Matrix (W × C) (W × A) ℂ) (ρ : Matrix (W × A) (W × A) ℂ)
    (F : W → Matrix A A ℂ) (passed : Finset W) (ν μ γ δ : ZMod 8) :
    let Q (f : ZMod 8) (e : Bool) := nativeMBQCAnglePauli f e ⊗ₖ (1 : Matrix A A ℂ)
    let lift (d : W) := (1 : Matrix W W ℂ) ⊗ₖ F d
    let rawL (p : W × W) d := nativeMBQCReindexedAngleCharacter ν γ δ p • (retainedPaddedBranch M d p * lift d)
    let rawR (p : W × W) d := nativeMBQCReindexedAngleCharacter μ γ δ p • (retainedPaddedBranch N d p * lift d)
    let V (f : ZMod 8) (e : Bool) := nativeMBQCAngleCoefficient f γ δ e • Q f e
    let σ (e f : Bool) := V ν e * ρ * (V μ f)ᴴ
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ passed, rawL p d * ρ * (rawR p d)ᴴ) =
      ∑ e : Bool, ∑ f : Bool, ∑ q : W × W, ∑ d ∈ passed,
        (retainedDecodedPauliBranch (measuredPauliCoeff (M * Q ν e)) d q * lift d) * σ e f *
          (retainedDecodedPauliBranch (measuredPauliCoeff (N * Q μ f)) d q * lift d)ᴴ := by
  intro Q lift rawL rawR V σ
  let outerL (e : Bool) (p : W × W) (d : W) := retainedPaddedBranch (M * Q ν e) d p * lift d
  let outerR (f : Bool) (p : W × W) (d : W) := retainedPaddedBranch (N * Q μ f) d p * lift d
  have hL (p : W × W) (d : W) : rawL p d = ∑ e, outerL e p d * V ν e := by
    have h := nativeMBQCMeasuredAngleBranch M (F d) d p ν γ δ
    simpa only [rawL,outerL,V,Matrix.mul_smul] using h
  have hR (p : W × W) (d : W) : rawR p d = ∑ f, outerR f p d * V μ f := by
    have h := nativeMBQCMeasuredAngleBranch N (F d) d p μ γ δ
    simpa only [rawR,outerR,V,Matrix.mul_smul] using h
  have hPair (p : W × W) (d : W) : rawL p d * ρ * (rawR p d)ᴴ =
      ∑ e : Bool, ∑ f : Bool, outerL e p d * σ e f * (outerR f p d)ᴴ := by
    rw [hL,hR,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
    simp only [Matrix.mul_sum,Matrix.conjTranspose_mul,σ,Matrix.mul_assoc]
  let g (i : Bool × Bool) (p : W × W) (d : W) := outerL i.1 p d * σ i.1 i.2 * (outerR i.2 p d)ᴴ
  simp_rw [hPair]
  have hSwap :
      (∑ p : W × W, ∑ d ∈ passed, ∑ e : Bool, ∑ f : Bool, g (e,f) p d) =
        ∑ i : Bool × Bool, ∑ p : W × W, ∑ d ∈ passed, g i p d := by
    have hPairProd (p : W × W) (d : W) : (∑ e : Bool, ∑ f : Bool, g (e,f) p d) =
        ∑ i : Bool × Bool, g i p d := (Fintype.sum_prod_type (fun i => g i p d)).symm
    simp_rw [hPairProd]
    calc
      _ = ∑ p : W × W, ∑ i : Bool × Bool, ∑ d ∈ passed, g i p d := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  change (Fintype.card (W × W) : ℂ)⁻¹ •
    (∑ p : W × W, ∑ d ∈ passed, ∑ e : Bool, ∑ f : Bool, g (e,f) p d) = _
  rw [hSwap,Finset.smul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  have h := retainedReport_cross_feedback (M * Q ν e) (N * Q μ f) (σ e f) F (fun _ => 1)
    (fun _ => norm_one) passed
  simpa only [g,outerL,outerR,one_smul] using h

end

end QSampVerif.NativeFixedTranscript
