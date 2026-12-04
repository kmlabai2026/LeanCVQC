import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawHorizontal

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev Ch := MBQCOriginalKeyCharacter

/-- The original public ciphertext coefficient for one horizontal Fourier
part. It retains the full raw response and only uses public data and the
fixed signed character index on this ket side. -/
def mbqcOriginalHorizontalCharacterOuter {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (G : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (raw : Qubits s.outW.length) (χ τ : Ch) (b : Bool) (q : W × W) : Matrix (Qubits n) (Bool × R) ℂ :=
  let E := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
  let Q := mbqcMeasuredCharacterGauge (mbqcOriginalHorizontalCharacterGaugeIndex χ τ b)
  let msg := List.ofFn (phaseBits δ)
  equatorCharacter χ.1 (-δ) • measuredPauliCoeff (nativeMBQCDirectRound s cap msg (G*V) raw * Q) q

/-- The original clear local factor for one horizontal Fourier part,
with all unaddressed vertex and reference bits carried jointly. -/
def mbqcOriginalHorizontalCharacterClear {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : W × (Bool × R) → ℂ) (χ τ : Ch) (b : Bool) (q : W × W) (d : W) : Bool × R → ℂ :=
  let E := nativeMBQCMeasuredChart R
  let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E
  let Q := mbqcMeasuredCharacterGauge (mbqcOriginalHorizontalCharacterGaugeIndex χ τ b)
  mbqcOriginalHorizontalCharacterLocal mode χ τ d b • mbqcMeasuredRowClear mode (Qᴴ *ᵥ (U *ᵥ ψ)) q d

/-- One charged side of the exact original native horizontal average. -/
def mbqcOriginalHorizontalCharacterFrame {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : Key) (rest : Matrix R R ℂ) (G : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (ψ : W × (Bool × R) → ℂ) (χ τ : Ch) (q : W × W) (d : W) : Qubits n → ℂ :=
  let new := padXT key.1 key.2 ⊗ₖ rest
  mbqcOriginalKeyCharacter (mbqcOriginalCZCharacter χ τ).2 key • ∑ b : Bool,
    mbqcOriginalHorizontalCharacterOuter s cap δ G raw χ τ b q *ᵥ
      (new *ᵥ mbqcOriginalHorizontalCharacterClear mode ψ χ τ b q d)

private def wordDyad {A : Type*} (u v : A → ℂ) : Matrix A A ℂ := Matrix.vecMulVec u (star v)

/-- The weighted horizontal read on the literal original answer
operator. The complete input masking map and the accepted decoded
condition are the ones on the physical raw reply. The coherent output
has a common measured Pauli and decoded row on both sides. -/
theorem nativeMBQCOriginalFixedRawHorizontal_characterRows {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : Key) (rest : Matrix R R ℂ) (G H : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (χ τ χ' τ' : Ch) :
    let pass := nativeMBQCOriginalHorizontalPass mode
    let E := nativeMBQCMeasuredChart R
    let msg := List.ofFn (phaseBits δ)
    let decoded (p : W × W) := nativeMBQCDirectClippedWord cap raw+p.1
    let physical (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (p : W × W) :=
      let o := mbqcOriginalHorizontalOpening mode δ key p (decoded p)
      let pad := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix E E
      (mbqcOriginalKeyCharacter f o.left * mbqcOriginalKeyCharacter g o.right) •
        ((answerOperator s msg raw * K * pad) *ᵥ ξ)
    let framed := mbqcOriginalHorizontalCharacterFrame s cap raw mode δ key rest
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, if pass (decoded p) then
      Matrix.vecMulVec (physical G ψ χ τ p) (star (physical H φ χ' τ' p)) else 0) =
      ∑ q : W × W, ∑ d : W, if pass d then
        Matrix.vecMulVec (framed G ψ χ τ q d) (star (framed H φ χ' τ' q d)) else 0 := by
  intro pass E msg decoded physical framed
  let branch (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (p : W × W) (d : W) :=
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    (mbqcOriginalKeyCharacter f o.left * mbqcOriginalKeyCharacter g o.right) •
      (nativeMBQCOriginalDirectHorizontalBranch s cap K raw mode δ key p d rest *ᵥ ξ)
  have hSupp (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ)
      (f g : Ch) (p : W × W) (d : W) :
      branch K ξ f g p d = if d = decoded p then physical K ξ f g p else 0 := by
    by_cases hd : d = decoded p
    · subst d
      simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,decoded,physical,msg,E,if_true]
    · have h : d ≠ nativeMBQCDirectClippedWord cap raw+p.1 := hd
      simp only [branch,nativeMBQCOriginalDirectHorizontalBranch_raw,h,hd,if_false,Matrix.zero_mulVec,smul_zero]
  have hPhysical (p : W × W) : (if pass (decoded p) then
      wordDyad (physical G ψ χ τ p) (physical H φ χ' τ' p) else 0) =
      ∑ d : W, if pass d then wordDyad (branch G ψ χ τ p d) (branch H φ χ' τ' p d) else 0 := by
    have h (d : W) : (if pass d then wordDyad (branch G ψ χ τ p d) (branch H φ χ' τ' p d) else 0) =
        if d = decoded p then (if pass (decoded p) then
          wordDyad (physical G ψ χ τ p) (physical H φ χ' τ' p) else 0) else 0 := by
      by_cases hd : d = decoded p
      · subst d
        simp only [hSupp,if_true]
      · simp only [hSupp,hd,if_false,wordDyad,star_zero,Matrix.vecMulVec_zero,ite_self]
    simp_rw [h]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hRow (d : W) : (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, if pass d then
        wordDyad (branch G ψ χ τ p d) (branch H φ χ' τ' p d) else 0) =
      ∑ q : W × W, if pass d then wordDyad (framed G ψ χ τ q d) (framed H φ χ' τ' q d) else 0 := by
    cases hd : pass d
    · simp only [Bool.false_eq_true,if_false,Finset.sum_const_zero,smul_zero]
    · simp only [if_true]
      exact nativeMBQCOriginalHorizontal_characterCross s cap raw mode δ key rest d G H ψ φ χ τ χ' τ'
  change _ • ∑ p, (if pass (decoded p) then wordDyad (physical G ψ χ τ p) (physical H φ χ' τ' p) else 0) =
    ∑ q, ∑ d, if pass d then wordDyad (framed G ψ χ τ q d) (framed H φ χ' τ' q d) else 0
  simp only [hPhysical]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (W × W))),Finset.smul_sum]
  simp only [hRow]
  exact Finset.sum_comm

end

end QSampVerif.NativeFixedTranscript
