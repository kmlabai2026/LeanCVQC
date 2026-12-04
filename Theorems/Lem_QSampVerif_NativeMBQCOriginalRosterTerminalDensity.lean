import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCross
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalReplay
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

private theorem dyad_submatrix {A B : Type*} (f : B → A) (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).submatrix f f = Matrix.vecMulVec (ψ ∘ f) (star (ψ ∘ f)) := by
  ext i j
  rfl

private theorem rawDyad {A B : Type*} [Fintype A] (G : Matrix B A ℂ) (ψ : A → ℂ) :
    G * Matrix.vecMulVec ψ (star ψ) * Gᴴ = Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The complete original arbitrary-prover terminal raw path is a
single ciphertext product on the correct converted binary key.
The other original copy rows and all external ciphertext stay joint. -/
theorem nativeMBQCOriginalRosterTerminalRaw_density {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (P : Prover) (plans : List MBQCCopyPlan) (keys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (before : Transcript) (hBefore : before.length = mbqcPlanEdgeRounds plans)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) (start : ℕ)
    (raw : Path P start (mbqcOriginalTerminalSizes plans).sum) (aux : Matrix S S ℂ)
    (E : A ≃ ((Σ j : Fin plans.length, Fin plans[j].shape.rows) → Bool) × S)
    (old : Matrix A A ℂ) (G : Matrix (Qubits P.n) A ℂ) (ψ : A → ℂ)
    (hPad : old = (mbqcOriginalPadBank (mbqcOriginalTerminalReplayKey plans keys mask V x before) aux).submatrix E E) :
    let k := (mbqcOriginalTerminalSizes plans).sum
    let q := mbqcOriginalTerminalReplayKey plans keys mask V x before
    let p := fun row => ((q row).1,downgradePhase (q row).1 (q row).2)
    let τ := fun row => downgradeCommand (q row).1 (q row).2
    let msg (tr : Transcript) := mbqcOriginalTerminalSend plans τ (tr.length-before.length)
    let B := adaptivePathKraus P msg start k raw before
    let K : Matrix (Qubits P.n) (((Σ j : Fin plans.length, Fin plans[j].shape.rows) → Bool) × S) ℂ :=
      (B * (G.submatrix id E.symm)) * mbqcOriginalTerminalBankUndo τ
    let new := mbqcOriginalTerminalBankPauli p aux
    let v := (adaptivePath P (retainedNext plans keys mask V x) start k raw before (G *ᵥ (old *ᵥ ψ))).2
    let w := K *ᵥ (new *ᵥ (ψ ∘ E.symm))
    Matrix.vecMulVec v (star v) = Matrix.vecMulVec w (star w) := by
  intro k q p τ msg B K new v w
  let hPath := retainedNext_terminal_path P plans keys mask V x before hBefore hCols start raw (G *ᵥ (old *ᵥ ψ))
  have hV : v = B *ᵥ (G *ᵥ (old *ᵥ ψ)) := by
    simpa only [B,adaptivePathKraus_apply] using congrArg Prod.snd hPath
  have hCross := mbqcOriginalTerminalCross_of_pad E q aux old hPad (B * G) (B * G)
    (Matrix.vecMulVec ψ (star ψ))
  change (B * G * old) * Matrix.vecMulVec ψ (star ψ) * (B * G * old)ᴴ =
    ((B * G).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new)) *
      (Matrix.vecMulVec ψ (star ψ)).submatrix E.symm E.symm *
      ((B * G).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new))ᴴ at hCross
  rw [dyad_submatrix,rawDyad,rawDyad] at hCross
  have hOuter : (B * G).submatrix id E.symm = B * G.submatrix id E.symm := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hK : (B * G.submatrix id E.symm) * (mbqcOriginalTerminalBankUndo τ * new) = K * new := by
    exact (Matrix.mul_assoc (B * G.submatrix id E.symm) (mbqcOriginalTerminalBankUndo τ) new).symm
  rw [hOuter,hK,Matrix.mul_assoc B G old] at hCross
  rw [hV]
  simpa only [w,Matrix.mulVec_mulVec] using hCross

/-- Summing all original terminal raw responses preserves the incoming
ciphertext Gram matrix under the published terminal inverse. -/
theorem mbqcOriginalTerminalRaw_gram {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (P : Prover) (next : Transcript → Str) (start count : ℕ) (past : Transcript)
    (τ : I → ZMod 4) (G : Matrix (Qubits P.n) ((I → Bool) × S) ℂ) :
    let U := mbqcOriginalTerminalBankUndo τ
    let K (a : Path P start count) := (adaptivePathKraus P next start count a past * G) * U
    (∑ a : Path P start count, (K a)ᴴ * K a) = Uᴴ * (Gᴴ * G) * U := by
  intro U K
  let B (a : Path P start count) := adaptivePathKraus P next start count a past
  let L := G * U
  have hTerm (a : Path P start count) : (K a)ᴴ * K a = Lᴴ * ((B a)ᴴ * B a) * L := by
    simp only [K,L,B,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hTerm]
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  change Lᴴ * (∑ a, (adaptivePathKraus P next start count a past)ᴴ * adaptivePathKraus P next start count a past) * L = _
  rw [adaptivePathKraus_gram,Matrix.mul_one]
  simp only [L,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end QSampVerif
