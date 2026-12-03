import Theorems.Lem_QSampVerif_NativeMBQCMeasuredChart
import Theorems.Lem_QSampVerif_NativeMBQCReconstructedKey

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The literal private opening applies the original X/T pads, invokes
the prover on the published command, and selects the compatible raw
response. A conflicting copied report has zero amplitude. -/
def nativeMBQCOriginalHorizontalBranch {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : W × W) (d : W) (rest : Matrix R R ℂ) :
    Matrix (Qubits n) (W × (Bool × R)) ℂ :=
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let chart := nativeMBQCMeasuredChart R
  let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  (nativeMBQCCarriedRound s cap msg physical K a * old).submatrix (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id

/-- The original pad opening and its measured form differ by a single
phase shared by all carried ciphertext operators. -/
theorem nativeMBQCOriginalHorizontalBranch_factor {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : W × W) (d : W) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := (match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest
    let oldP := (1 : Matrix W W ℂ) ⊗ₖ P
    let msg := List.ofFn (phaseBits δ)
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ K : Matrix (Qubits n) (W × (Bool × R)) ℂ,
      nativeMBQCOriginalHorizontalBranch s cap physical K a mode δ key p d rest =
        c • (retainedPaddedBranch (nativeMBQCCarriedRound s cap msg physical (K * V) a) d p * oldP * U) := by
  intro chart V U P oldP msg
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  have h := mbqcOriginalHorizontalOpening_data mode δ key p d
  rcases h with ⟨hCommand,hPads,hRaw,_⟩
  have hPad := mbqcOriginalHorizontalOpening_survivingPad mode δ key p d
  have hRaw' : (fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = d+p.1 := by
    funext j
    rw [Fin.eq_zero j]
    exact hRaw
  obtain ⟨c,hc,h⟩ := nativeMBQCCarriedRound_originalXT s cap physical a mode o.left o.right o.mask rest
  refine ⟨c,hc,fun K => ?_⟩
  specialize h K d
  dsimp only at h
  rw [hCommand,hPads,hPad] at h
  have hMask : (fun _ : Fin 1 => (o.mask.toNat : ZMod 2)) = p.1 := congrArg Prod.fst hPads
  rw [hMask] at h
  dsimp only [nativeMBQCOriginalHorizontalBranch]
  rw [hRaw']
  exact h

private theorem phaseDyad {A : Type*} (u v : A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    Matrix.vecMulVec (c • u) (star (c • v)) = Matrix.vecMulVec u (star v) := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext i j
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  rw [show c * u i * (star (v j) * star c) = (c * star c) * (u i * star (v j)) by ring,hNorm,one_mul]

/-- Average the physical original-key cross term for any actual raw response.
The private decoded branches become a common measured Pauli history,
while the public inverse and the updated key remain in the carried operator.
This holds with distinct incoming operators and arbitrary entangled or faulty
plaintext on the two sides, for both real and trap copies. -/
theorem nativeMBQCOriginalHorizontal_twirl {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (pass : W → Bool) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let P := padXT key.1 key.2 ⊗ₖ rest
    let localPart (F : W × (Bool × R) → ℂ) (q : W × W) :=
      let input := U *ᵥ F
      decodedCopyVector pass (match mode with
        | .real _ => teleportCopyBranch q input
        | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
    let physicalBranch (M : Matrix (Qubits n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :=
      nativeMBQCOriginalHorizontalBranch s cap physical M a mode δ key p d rest
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ))) =
      ∑ q : W × W, (nativeMBQCPauliRawBranch s cap msg physical (K * V) q a * P) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativeMBQCPauliRawBranch s cap msg physical (L * V) q a * P)ᴴ := by
  intro chart V U msg P localPart physicalBranch
  let oldP (d : W) := (1 : Matrix W W ℂ) ⊗ₖ
    ((match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest)
  let B (M : Matrix (Qubits n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :=
    retainedPaddedBranch (nativeMBQCCarriedRound s cap msg physical (M * V) a) d p * oldP d
  have hc (p : W × W) (d : W) :
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ)) =
        Matrix.vecMulVec (B K p d *ᵥ (U *ᵥ ψ)) (star (B L p d *ᵥ (U *ᵥ φ))) := by
    obtain ⟨c,hc,h⟩ := nativeMBQCOriginalHorizontalBranch_factor s cap physical a mode δ key p d rest
    have hK : physicalBranch K p d = c • (B K p d * U) := h K
    have hL : physicalBranch L p d = c • (B L p d * U) := h L
    rw [hK,hL]
    simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,phaseDyad _ _ c hc]
  simp_rw [hc]
  cases hMode : mode with
  | real γ =>
    have h := nativeMBQCCarriedRound_teleportation_cross s cap msg physical (K * V) (L * V) a
      (U *ᵥ ψ) (U *ᵥ φ) key.1 key.2 rest pass
    simpa only [B,oldP,localPart,P,hMode] using h
  | trap checked =>
    have h := nativeMBQCCarriedRound_trap_cross s cap msg physical (K * V) (L * V) a
      P (U *ᵥ ψ) (U *ᵥ φ) pass
    simpa only [B,oldP,localPart,P,hMode] using h

end

end QSampVerif.NativeFixedTranscript
