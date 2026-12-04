import Theorems.Lem_QSampVerif_NativeMBQCLiteralHorizontalAverage
import Theorems.Lem_QSampVerif_NativePacketDirectResponse

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- The verifier reads only the first clipped bit, with the literal
zero default. A native prover can have an empty workspace or reply. -/
def nativeMBQCDirectClippedWord {m : ℕ} (cap : ℕ) (a : Qubits m) : W :=
  fun _ => ((nativeMBQCClippedFirst cap a).toNat : ZMod 2)

/-- Split the output bit label separately from the native prover basis. -/
def nativeMBQCDirectRound {n : ℕ} {C : Type*}
    (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) : Matrix (W × Qubits n) (W × C) ℂ :=
  (nativePacketResponse s (nativeMBQCDirectClippedWord cap) msg * K).submatrix
    (fun p => (p.1,p.2,a)) id

theorem nativeMBQCDirectRound_apply {n : ℕ} {C : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (b : W) (y : Qubits n) (p : W × C) :
    nativeMBQCDirectRound s cap msg K a (b,y) p =
      if b = nativeMBQCDirectClippedWord cap a then (answerOperator s msg a * K) y p else 0 :=
  nativePacketResponse_raw_mul s (nativeMBQCDirectClippedWord cap) msg K a b y p

theorem nativeMBQCDirectRound_comp {n : ℕ} {C D : Type*} [Fintype C] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (W × C) ℂ) (M : Matrix (W × C) (W × D) ℂ) (a : Qubits s.outW.length) :
    nativeMBQCDirectRound s cap msg (K * M) a = nativeMBQCDirectRound s cap msg K a * M := by
  unfold nativeMBQCDirectRound
  rw [← Matrix.mul_assoc, Matrix.submatrix_mul _ M _ id id Function.bijective_id,Matrix.submatrix_id_id]

theorem nativeMBQCDirectRound_measuredPauliCoeff {n : ℕ} {C : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (W × C) ℂ) (a : Qubits s.outW.length) (q : W × W) :
    measuredPauliCoeff (nativeMBQCDirectRound s cap msg K a) q =
      nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg K a q := rfl

/-- The literal private opening applies the original X/T pads, invokes
the prover on the published command, and selects the compatible raw
response. A conflicting copied report has zero amplitude. -/
def nativeMBQCOriginalDirectHorizontalBranch {n : ℕ} {R : Type*} [Fintype R]
    (s : RoundStep n) (cap : ℕ)
    (K : Matrix (Qubits n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : W × W) (d : W) (rest : Matrix R R ℂ) :
    Matrix (Qubits n) (W × (Bool × R)) ℂ :=
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let chart := nativeMBQCMeasuredChart R
  let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  (nativeMBQCDirectRound s cap msg K a * old).submatrix (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id

/-- The original pad opening and its measured form differ by a single
phase shared by all carried ciphertext operators. -/
theorem nativeMBQCOriginalDirectHorizontalBranch_factor {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length)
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
      nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ key p d rest =
        c • (retainedPaddedBranch (nativeMBQCDirectRound s cap msg (K * V) a) d p * oldP * U) := by
  intro chart V U P oldP msg
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  have h := mbqcOriginalHorizontalOpening_data mode δ key p d
  rcases h with ⟨hCommand,hPads,hRaw,_⟩
  have hPad := mbqcOriginalHorizontalOpening_survivingPad mode δ key p d
  have hRaw' : (fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = d+p.1 := by
    funext j
    rw [Fin.eq_zero j]
    exact hRaw
  obtain ⟨c,hc,h⟩ := nativeMBQCOriginalXT_branch (B := Qubits n) mode o.left o.right o.mask rest
  refine ⟨c,hc,fun K => ?_⟩
  specialize h (nativeMBQCDirectRound s cap msg K a) d
  dsimp only at h
  rw [hCommand,hPads,hPad] at h
  have hMask : (fun _ : Fin 1 => (o.mask.toNat : ZMod 2)) = p.1 := congrArg Prod.fst hPads
  rw [hMask] at h
  dsimp only [nativeMBQCOriginalDirectHorizontalBranch]
  rw [hRaw',nativeMBQCDirectRound_comp]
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
theorem nativeMBQCOriginalDirectHorizontal_twirl {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ)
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
      nativeMBQCOriginalDirectHorizontalBranch s cap M a mode δ key p d rest
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ))) =
      ∑ q : W × W, (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (K * V) a q * P) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (L * V) a q * P)ᴴ := by
  intro chart V U msg P localPart physicalBranch
  let oldP (d : W) := (1 : Matrix W W ℂ) ⊗ₖ
    ((match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest)
  let B (M : Matrix (Qubits n) (W × (Bool × R)) ℂ) (p : W × W) (d : W) :=
    retainedPaddedBranch (nativeMBQCDirectRound s cap msg (M * V) a) d p * oldP d
  have hc (p : W × W) (d : W) :
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ)) =
        Matrix.vecMulVec (B K p d *ᵥ (U *ᵥ ψ)) (star (B L p d *ᵥ (U *ᵥ φ))) := by
    obtain ⟨c,hc,h⟩ := nativeMBQCOriginalDirectHorizontalBranch_factor s cap a mode δ key p d rest
    have hK : physicalBranch K p d = c • (B K p d * U) := h K
    have hL : physicalBranch L p d = c • (B L p d * U) := h L
    rw [hK,hL]
    simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,phaseDyad _ _ c hc]
  simp_rw [hc]
  let M := nativeMBQCDirectRound s cap msg (K * V) a
  let N := nativeMBQCDirectRound s cap msg (L * V) a
  cases hMode : mode with
  | real γ =>
    have h := teleportation_retainedReport_copyRecord_cross M N (U *ᵥ ψ) (U *ᵥ φ) key.1 key.2 rest pass
    dsimp only at h
    simp_rw [traceExtracted_decodedCopyVector_apply_cross] at h
    simpa only [B,oldP,localPart,P,hMode,M,N,nativeMBQCDirectRound_measuredPauliCoeff] using h
  | trap checked =>
    have h := TrapCopy.trap_retainedReport_copyRecord_cross M N P (U *ᵥ ψ) (U *ᵥ φ) pass
    simpa only [B,oldP,localPart,P,hMode,M,N,nativeMBQCDirectRound_measuredPauliCoeff] using h

end

end QSampVerif.NativeFixedTranscript
