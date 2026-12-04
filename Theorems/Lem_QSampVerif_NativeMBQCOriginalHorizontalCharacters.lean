import Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterCuts
import Theorems.Lem_QSampVerif_NativeMBQCMeasuredCharacterRows

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2
private abbrev Ch := MBQCOriginalKeyCharacter

/-- The consumed original key's two measured Pauli charges. CZ sends
its equatorial parity to the neighbor and supplies the neighbor's
parity to the measured vertex's binary character. -/
def mbqcOriginalHorizontalCharacterGaugeIndex (χ τ : Ch) (b : Bool) : W × W :=
  (fun _ => (mbqcOriginalCZCharacter χ τ).1.2 + if b then 1 else 0,fun _ => equatorParity χ.1)

/-- The original copied decoded row and the choice of the Fourier
summand determine the scalar on the private clear factor. -/
def mbqcOriginalHorizontalCharacterLocal (mode : MBQCHorizontalMode) (χ τ : Ch) (d : W) (b : Bool) : ℂ :=
  mbqcOriginalCharacterFeedback mode (mbqcOriginalCZCharacter χ τ).2 d * angleComponent χ.1 mode.angle b

private theorem horizontalCharacterTerm_factor (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (χ τ : Ch) (p : W × W) (d : W) (b : Bool) :
    mbqcOriginalHorizontalCharacterTerm mode δ p d χ τ b =
      (equatorCharacter χ.1 (-δ) * mbqcOriginalHorizontalCharacterLocal mode χ τ d b) *
        padCharacter (mbqcOriginalHorizontalCharacterGaugeIndex χ τ b) p := by
  unfold mbqcOriginalHorizontalCharacterTerm mbqcOriginalHorizontalCharacterLocal padCharacter
  simp only [mbqcOriginalHorizontalCharacterGaugeIndex,dotProduct,Fin.sum_univ_one,PauliBinary.sign_add]
  ring

private theorem openingCharacter_sum (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (χ τ : Ch) (key : Key) (p : W × W) (d : W) :
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let next := mbqcOriginalKeyCharacter (mbqcOriginalCZCharacter χ τ).2 key
    mbqcOriginalKeyCharacter χ o.left * mbqcOriginalKeyCharacter τ o.right =
      ∑ b : Bool, ((next * equatorCharacter χ.1 (-δ)) *
        mbqcOriginalHorizontalCharacterLocal mode χ τ d b) * padCharacter (mbqcOriginalHorizontalCharacterGaugeIndex χ τ b) p := by
  intro o next
  have h := mbqcOriginalHorizontalOpening_character mode δ key p d χ τ
  dsimp only at h
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hTerm := horizontalCharacterTerm_factor mode δ χ τ p d b
  unfold mbqcOriginalHorizontalCharacterTerm at hTerm
  change next * (equatorCharacter χ.1 (-δ) * PauliBinary.sign (equatorParity χ.1 * p.1 0)) *
    mbqcOriginalCharacterFeedback mode (mbqcOriginalCZCharacter χ τ).2 d *
      (angleComponent χ.1 mode.angle b * PauliBinary.sign
        (((mbqcOriginalCZCharacter χ τ).1.2 + if b then 1 else 0) * p.2 0)) = _
  rw [show ∀ c k x y a : ℂ, c * (k * x) * y * a = c * ((k * x) * y * a) by intros; ring,hTerm]
  ring

private def dyad {A : Type*} (u v : A → ℂ) : Matrix A A ℂ := Matrix.vecMulVec u (star v)

private theorem dyad_smul {A : Type*} (c e : ℂ) (u v : A → ℂ) :
    dyad (c • u) (e • v) = (c * star e) • dyad u v := by
  ext i j
  simp only [dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  ring

private theorem dyad_commonPhase {A : Type*} (u v : A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    dyad (c • u) (c • v) = dyad u v := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  rw [dyad_smul,hNorm,one_smul]

private theorem dyad_sum_cross {A U V : Type*} [Fintype U] [Fintype V]
    (u : U → A → ℂ) (v : V → A → ℂ) :
    dyad (∑ i, u i) (∑ j, v j) = ∑ i, ∑ j, dyad (u i) (v j) := by
  ext i j
  simp only [dyad,Finset.sum_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem dx_average {A P Q U V : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
    (c : ℂ) (L : U → P → A → ℂ) (R : V → P → A → ℂ) (K : U → Q → A → ℂ) (M : V → Q → A → ℂ)
    (h : ∀ i j, c • ∑ p, dyad (L i p) (R j p) = ∑ q, dyad (K i q) (M j q)) :
    c • (∑ p, dyad (∑ i, L i p) (∑ j, R j p)) = ∑ q, dyad (∑ i, K i q) (∑ j, M j q) := by
  simp only [dyad_sum_cross]
  calc
    _ = ∑ i, ∑ j, c • ∑ p, dyad (L i p) (R j p) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset P)),Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (s := (Finset.univ : Finset P)),Finset.smul_sum]
    _ = ∑ i, ∑ j, ∑ q, dyad (K i q) (M j q) := by simp_rw [h]
    _ = _ := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Q))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (s := (Finset.univ : Finset Q))]

/-- In the original native horizontal opening at a fixed copied decoded
row, the two charged incoming X/T pads yield the exact coherent Pauli
average. Each ket and bra gets its own two Fourier terms; both sides
keep the same original raw reply, measured Pauli, and decoded record. -/
theorem nativeMBQCOriginalHorizontal_characterCross {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (raw : Qubits s.outW.length) (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (key : Key) (rest : Matrix R R ℂ) (d : W) (G H : Matrix (Qubits n) (W × (Bool × R)) ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (χ τ χ' τ' : Ch) :
    let e := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
    let msg := List.ofFn (phaseBits δ)
    let new := padXT key.1 key.2 ⊗ₖ rest
    let physical (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (p : W × W) :=
      let o := mbqcOriginalHorizontalOpening mode δ key p d
      (mbqcOriginalKeyCharacter f o.left * mbqcOriginalKeyCharacter g o.right) •
        (nativeMBQCOriginalDirectHorizontalBranch s cap K raw mode δ key p d rest *ᵥ ξ)
    let framed (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (q : W × W) :=
      mbqcOriginalKeyCharacter (mbqcOriginalCZCharacter f g).2 key • ∑ b : Bool,
        let Q := mbqcMeasuredCharacterGauge (mbqcOriginalHorizontalCharacterGaugeIndex f g b)
        let pub := equatorCharacter f.1 (-δ) • measuredPauliCoeff (nativeMBQCDirectRound s cap msg (K*V) raw * Q) q
        let clear := mbqcOriginalHorizontalCharacterLocal mode f g d b •
          mbqcMeasuredRowClear mode (Qᴴ *ᵥ (U *ᵥ ξ)) q d
        pub *ᵥ (new *ᵥ clear)
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      Matrix.vecMulVec (physical G ψ χ τ p) (star (physical H φ χ' τ' p))) =
      ∑ q : W × W, Matrix.vecMulVec (framed G ψ χ τ q) (star (framed H φ χ' τ' q)) := by
  intro e V U msg new physical framed
  let read (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) := nativeMBQCDirectRound s cap msg (K*V) raw
  let old := (1 : Matrix W W ℂ) ⊗ₖ mbqcMeasuredRowPriorPad mode key rest d
  let coeff (f g : Ch) (b : Bool) := (mbqcOriginalKeyCharacter (mbqcOriginalCZCharacter f g).2 key *
    equatorCharacter f.1 (-δ)) * mbqcOriginalHorizontalCharacterLocal mode f g d b
  let L (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (b : Bool) (p : W × W) :=
    coeff f g b • (padCharacter (mbqcOriginalHorizontalCharacterGaugeIndex f g b) p •
      ((retainedPaddedBranch (read K) d p * old) *ᵥ (U *ᵥ ξ)))
  let F (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (b : Bool) (q : W × W) :=
    let Q := mbqcMeasuredCharacterGauge (mbqcOriginalHorizontalCharacterGaugeIndex f g b)
    coeff f g b • (measuredPauliCoeff (read K * Q) q *ᵥ
      (new *ᵥ mbqcMeasuredRowClear mode (Qᴴ *ᵥ (U *ᵥ ξ)) q d))
  have hPhysical (p : W × W) : dyad (physical G ψ χ τ p) (physical H φ χ' τ' p) =
      dyad (∑ b, L G ψ χ τ b p) (∑ b, L H φ χ' τ' b p) := by
    obtain ⟨phase,hNorm,h⟩ := nativeMBQCOriginalDirectHorizontalBranch_factor s cap raw mode δ key p d rest
    have hPlaced (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) :
        nativeMBQCOriginalDirectHorizontalBranch s cap K raw mode δ key p d rest =
          phase • ((retainedPaddedBranch (read K) d p * old) * U) := h K
    have hSide (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) :
        physical K ξ f g p = phase • ∑ b, L K ξ f g b p := by
      dsimp only [physical]
      rw [hPlaced,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,smul_comm,openingCharacter_sum,
        Finset.sum_smul]
      simp only [L,coeff,smul_smul]
    rw [hSide,hSide,dyad_commonPhase _ _ _ hNorm]
  have hFramed (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (ξ : W × (Bool × R) → ℂ) (f g : Ch) (q : W × W) :
      framed K ξ f g q = ∑ b, F K ξ f g b q := by
    simp only [framed,F,coeff,read,Finset.smul_sum,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_assoc]
    simp_rw [show ∀ b, mbqcOriginalHorizontalCharacterLocal mode f g d b * equatorCharacter f.1 (-δ) =
      equatorCharacter f.1 (-δ) * mbqcOriginalHorizontalCharacterLocal mode f g d b from fun _ => mul_comm _ _]
  change _ • ∑ p, dyad (physical G ψ χ τ p) (physical H φ χ' τ' p) =
    ∑ q, dyad (framed G ψ χ τ q) (framed H φ χ' τ' q)
  simp only [hPhysical,hFramed]
  apply dx_average
  intro b b'
  have h := nativeMBQCMeasuredRow_characterCross (read G) (read H) (U *ᵥ ψ) (U *ᵥ φ) mode key rest d
    (mbqcOriginalHorizontalCharacterGaugeIndex χ τ b) (mbqcOriginalHorizontalCharacterGaugeIndex χ' τ' b')
  simp only [L,F,dyad_smul (coeff χ τ b) (coeff χ' τ' b'),← Finset.smul_sum]
  rw [smul_comm (Fintype.card (W × W) : ℂ)⁻¹]
  exact congrArg ((coeff χ τ b * star (coeff χ' τ' b')) • ·) h

end

end QSampVerif.NativeFixedTranscript
